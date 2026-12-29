import Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PreComm
import Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PrePairMultiExec

set_option linter.all false

/-! # Linear-time execution proof for `preCommProg`

LLM-generated; not checked by a human.
-/

set_option linter.style.longLine false
set_option synthInstance.maxSize 512

namespace Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PreComm

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Applications.Multi
open Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.Codec
open Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PrePairMulti

private abbrev vN      : Var := 0
private abbrev vM      : Var := 1
private abbrev vK      : Var := 2
private abbrev vVCnt   : Var := 3
private abbrev vECnt   : Var := 4
private abbrev vLen    : Var := 5
private abbrev vLen2   : Var := 6
private abbrev vEpA    : Var := 7
private abbrev vCapA   : Var := 8
private abbrev vDemA   : Var := 9
private abbrev vU      : Var := 10
private abbrev vEps    : Var := 11
private abbrev vEpsSgn : Var := 12
private abbrev vValid  : Var := 13
private abbrev vIdx    : Var := 14
private abbrev vPos    : Var := 15
private abbrev vTmp    : Var := 16
private abbrev vA      : Var := 17
private abbrev vB      : Var := 18
private abbrev vC      : Var := 19
private abbrev vArg    : Var := 20
private abbrev vClM    : Var := 21
private abbrev vPExp   : Var := 22
private abbrev vClP    : Var := 23
private abbrev vNval   : Var := 24
private abbrev vRval   : Var := 25
private abbrev vClR    : Var := 26
private abbrev vPowR   : Var := 27
private abbrev vSize   : Var := 28
private abbrev vBits   : Var := 29
private abbrev vEpsNum : Var := 30
private abbrev vEpsDen : Var := 31
private abbrev vMval   : Var := 32
private abbrev vMeff   : Var := 33
private abbrev vMaxV   : Var := 34
private abbrev vStA    : Var := 35
private abbrev vInP    : Var := 36
private abbrev vInN    : Var := 37
private abbrev vECard  : Var := 38
private abbrev vRowLen : Var := 39
private abbrev vI      : Var := 40
private abbrev vJ      : Var := 41

/-! ## 1. `readFlatBlocks_exec` -/

set_option maxHeartbeats 800000 in
-- Nested block-reading loop execution proof.
theorem readFlatBlocks_exec {procs : List Proc} {W : ℕ}
    {arrV cntV rowLenV curV iV jV tmpV : Var}
    (h1 : arrV ≠ curV) (h2 : arrV ≠ iV) (h3 : arrV ≠ jV) (h4 : arrV ≠ tmpV)
    (h5 : cntV ≠ arrV) (h6 : cntV ≠ curV) (h7 : cntV ≠ iV) (h8 : cntV ≠ jV) (h9 : cntV ≠ tmpV)
    (h10 : rowLenV ≠ arrV) (h11 : rowLenV ≠ curV) (h12 : rowLenV ≠ iV) (h13 : rowLenV ≠ jV) (h14 : rowLenV ≠ tmpV)
    (h15 : curV ≠ iV) (h16 : curV ≠ jV) (h17 : curV ≠ tmpV)
    (h18 : iV ≠ jV) (h19 : iV ≠ tmpV) (h20 : jV ≠ tmpV)
    {cnt rowLen : ℕ} {tags : List ℕ} {rows : List (List ℕ)} {rest : List ℕ} {st : State}
    (h1W : 1 < W) (hCnt : st.env cntV = cnt) (hRow : st.env rowLenV = rowLen)
    (hCntW : cnt < W) (hRowW : rowLen < W) (hTotW : cnt * rowLen + 1 < W) (hHeapW : st.heap.length < W)
    (htLen : tags.length = cnt) (hrLen : rows.length = cnt)
    (hEach : ∀ r ∈ rows, r.length = rowLen)
    (hIn : st.inStream = (List.zipWith List.cons tags rows).flatten ++ rest)
    (hTagsW : ∀ t ∈ tags, t < W) (hValsW : ∀ r ∈ rows, ∀ v ∈ r, v < W) :
    ∃ env' steps,
      Exec procs W (readFlatBlocks arrV cntV rowLenV curV iV jV tmpV) st
        ⟨env', st.heap ++ [rows.flatten.toArray], rest, st.outStream⟩ steps ∧
      steps ≤ 6 * (cnt + cnt * rowLen) + 6 ∧
      env' arrV = st.heap.length ∧
      (∀ z, z ≠ arrV → z ≠ curV → z ≠ iV → z ≠ jV → z ≠ tmpV → env' z = st.env z) := by
  have hflatLen : rows.flatten.length = cnt * rowLen := by
    rw [List.length_flatten]
    have hmap : rows.map List.length = List.replicate cnt rowLen := by
      apply List.ext_getElem (by simp [hrLen])
      intro i hi _; simp [hEach _ (List.getElem_mem _)]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  let b := st.heap.length
  let total := cnt * rowLen
  let a0 : Array ℕ := Array.replicate total 0
  let e1 := st.env.set arrV b
  let e2 := e1.set curV 0
  let e3 := e2.set iV 0
  have s1 : Exec procs W (.alloc arrV (.bin .mul (.var cntV) (.var rowLenV)) (.lit 0)) st
      ⟨e1, st.heap ++ [a0], st.inStream, st.outStream⟩ (total + 1) :=
    .alloc _ (by simp [evalExpr, evalBinOp, hCnt, hRow, hCntW, hRowW, total, show cnt * rowLen < W by omega])
      (by simp [evalExpr, show 0 < W by omega]) hHeapW
  have s2 : Exec procs W (.setVar curV (.lit 0))
      ⟨e1, st.heap ++ [a0], st.inStream, st.outStream⟩ ⟨e2, st.heap ++ [a0], st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have s3 : Exec procs W (.setVar iV (.lit 0))
      ⟨e2, st.heap ++ [a0], st.inStream, st.outStream⟩ ⟨e3, st.heap ++ [a0], st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hInner : ∀ (base : ℕ) (row : List ℕ) (tail : List ℕ) (j : ℕ) (ev : Env) (arr : Array ℕ)
      (hj : j ≤ rowLen) (hrl : row.length = rowLen) (hbt : base + rowLen ≤ total) (hsz : arr.size = total),
      ev arrV = b → ev rowLenV = rowLen → ev curV = base + j → ev jV = j →
      (∀ v ∈ row, v < W) →
      ∃ ev' arr' steps,
        Exec procs W (.whileLoop (.bin .less (.var jV) (.var rowLenV))
          (.seq (.readIn tmpV)
            (.seq (.store (.var arrV) (.var curV) (.var tmpV))
              (.seq (.setVar curV (.bin .add (.var curV) (.lit 1)))
                (.setVar jV (.bin .add (.var jV) (.lit 1)))))))
          ⟨ev, st.heap ++ [arr], row.drop j ++ tail, st.outStream⟩
          ⟨ev', st.heap ++ [arr'], tail, st.outStream⟩ steps ∧
        steps = 5 * (rowLen - j) + 1 ∧
        ∃ hsz' : arr'.size = total,
        (∀ t (ht : t < total), t < base + j → arr'[t]'(by omega) = arr[t]'(by omega)) ∧
        (∀ r (hr : j + r < rowLen), arr'[base + j + r]'(by omega) = row[j + r]'(by omega)) ∧
        ev' curV = base + rowLen ∧
        (∀ z, z ≠ curV → z ≠ jV → z ≠ tmpV → ev' z = ev z) := by
    intro base row tail j
    induction hrem : rowLen - j generalizing j with
    | zero =>
      intro ev arr hj hrl hbt hsz hA hR hCur hJ _
      have hj' : j = rowLen := by omega
      have hdrop : row.drop j = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hdrop, List.nil_append]
      refine ⟨ev, arr, 1, .whileFalse (by simp [evalExpr, evalBinOp, hJ, hR, hj', hRowW, h1W]),
        by simp, hsz, fun _ _ _ => rfl, fun r hr => by omega, by omega, fun _ _ _ _ => rfl⟩
    | succ d ih =>
      intro ev arr hj hrl hbt hsz hA hR hCur hJ hvW
      have hj_lt : j < rowLen := by omega
      have hc : evalExpr W ev (.bin .less (.var jV) (.var rowLenV)) = some 1 := by
        simp [evalExpr, evalBinOp, hJ, hR, show j < W by omega, hRowW, h1W, hj_lt]
      have hdrop : row.drop j = row[j]'(by omega) :: row.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
      let v := row[j]'(by omega)
      have hv_lt : v < W := hvW v (List.getElem_mem _)
      let ev1 := ev.set tmpV v
      let arr1 := arr.set (base + j) v (by omega)
      let ev2 := ev1.set curV (base + j + 1)
      let ev3 := ev2.set jV (j + 1)
      have t1 : Exec procs W (.readIn tmpV)
          ⟨ev, st.heap ++ [arr], row.drop j ++ tail, st.outStream⟩
          ⟨ev1, st.heap ++ [arr], row.drop (j + 1) ++ tail, st.outStream⟩ 1 :=
        .readIn _ (by rw [hdrop]; rfl) hv_lt
      have t2 : Exec procs W (.store (.var arrV) (.var curV) (.var tmpV))
          ⟨ev1, st.heap ++ [arr], row.drop (j + 1) ++ tail, st.outStream⟩
          ⟨ev1, st.heap ++ [arr1], row.drop (j + 1) ++ tail, st.outStream⟩ 1 := by
        have h := Exec.store (procs := procs) (W := W) (blkE := .var arrV) (idxE := .var curV) (valE := .var tmpV)
          (b := b) (idx := base + j) (v := v) (a := arr)
          ⟨ev1, st.heap ++ [arr], row.drop (j + 1) ++ tail, st.outStream⟩
          (by simp [evalExpr, ev1, Env.set_ne _ _ h4, hA, b, hHeapW])
          (by simp [evalExpr, ev1, Env.set_ne _ _ h17, hCur, show base + j < W by omega])
          (by simp [evalExpr, ev1, hv_lt])
          (by simp [b]) (by omega)
        have hset : (st.heap ++ [arr]).set b arr1 = st.heap ++ [arr1] := by
          simp [b, List.set_append_right]
        rwa [hset] at h
      have t3 : Exec procs W (.setVar curV (.bin .add (.var curV) (.lit 1)))
          ⟨ev1, st.heap ++ [arr1], row.drop (j + 1) ++ tail, st.outStream⟩
          ⟨ev2, st.heap ++ [arr1], row.drop (j + 1) ++ tail, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, ev1, Env.set_ne _ _ h17, hCur,
          show base + j < W by omega, h1W, show base + j + 1 < W by omega])
      have t4 : Exec procs W (.setVar jV (.bin .add (.var jV) (.lit 1)))
          ⟨ev2, st.heap ++ [arr1], row.drop (j + 1) ++ tail, st.outStream⟩
          ⟨ev3, st.heap ++ [arr1], row.drop (j + 1) ++ tail, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, ev2, ev1, Env.set_ne _ _ h16.symm, Env.set_ne _ _ h20,
          hJ, show j < W by omega, h1W, show j + 1 < W by omega])
      obtain ⟨ev', arr', k', hrec, hk', hsz', hlt', hge', hcur', hpres'⟩ :=
        ih (j + 1) (by omega) ev3 arr1 (by omega) hrl hbt (by simp [arr1, hsz])
          (by simp [ev3, ev2, ev1, Env.set_ne _ _ h3, Env.set_ne _ _ h1, Env.set_ne _ _ h4, hA])
          (by simp [ev3, ev2, ev1, Env.set_ne _ _ h13, Env.set_ne _ _ h11, Env.set_ne _ _ h14, hR])
          (by simp [ev3, ev2, Env.set_ne _ _ h16]; omega) (by simp [ev3]) hvW
      refine ⟨ev', arr', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 (.seq t3 t4))) hrec,
        by omega, hsz', ?_, ?_, hcur', ?_⟩
      · intro t ht htl
        rw [hlt' t ht (by omega)]
        exact Array.getElem_set_ne (by omega) (by omega) (by omega)
      · intro r hr
        cases r with
        | zero =>
          simp only [Nat.add_zero]
          rw [hlt' (base + j) (by omega) (by omega)]
          simp [arr1, v]
        | succ r' =>
          have := hge' r' (by omega)
          simp only [show base + (j + 1) + r' = base + j + (r' + 1) by omega,
            show j + 1 + r' = j + (r' + 1) by omega] at this
          exact this
      · intro z hz1 hz2 hz3
        rw [hpres' z hz1 hz2 hz3]
        simp [ev3, ev2, ev1, Env.set_ne _ _ hz2, Env.set_ne _ _ hz1, Env.set_ne _ _ hz3]
  have htakeLen : ∀ u, u ≤ cnt → (rows.take u).flatten.length = u * rowLen := by
    intro u hu
    rw [List.length_flatten]
    have hmap : (rows.take u).map List.length = List.replicate u rowLen := by
      apply List.ext_getElem (by simp [hrLen]; omega)
      intro q hq _
      simp only [List.getElem_map, List.getElem_take, List.getElem_replicate]
      exact hEach _ (List.getElem_mem _)
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hOuter : ∀ (i : ℕ) (ev : Env) (arr : Array ℕ) (hi : i ≤ cnt) (hsz : arr.size = total),
      ev arrV = b → ev cntV = cnt → ev rowLenV = rowLen → ev curV = i * rowLen → ev iV = i →
      (∀ t (ht : t < i * rowLen),
        arr[t]'(Nat.lt_of_lt_of_le ht (hsz.symm ▸ Nat.mul_le_mul_right rowLen hi)) =
        (rows.take i).flatten[t]'(by rw [htakeLen i hi]; exact ht)) →
      ∃ ev' arr' steps,
        Exec procs W (.whileLoop (.bin .less (.var iV) (.var cntV))
          (.seq (.readIn tmpV)
            (.seq (.setVar jV (.lit 0))
              (.seq (.whileLoop (.bin .less (.var jV) (.var rowLenV))
                (.seq (.readIn tmpV)
                  (.seq (.store (.var arrV) (.var curV) (.var tmpV))
                    (.seq (.setVar curV (.bin .add (.var curV) (.lit 1)))
                      (.setVar jV (.bin .add (.var jV) (.lit 1)))))))
                (.setVar iV (.bin .add (.var iV) (.lit 1)))))))
          ⟨ev, st.heap ++ [arr], ((List.zipWith List.cons tags rows).drop i).flatten ++ rest, st.outStream⟩
          ⟨ev', st.heap ++ [arr'], rest, st.outStream⟩ steps ∧
        steps ≤ (cnt - i) * (5 * rowLen + 5) + 1 ∧
        arr' = rows.flatten.toArray ∧
        (∀ z, z ≠ curV → z ≠ iV → z ≠ jV → z ≠ tmpV → ev' z = ev z) := by
    intro i
    induction hrem : cnt - i generalizing i with
    | zero =>
      intro ev arr hi hsz _ hC _ _ hI hpre
      have hi' : i = cnt := by omega
      have hdrop : (List.zipWith List.cons tags rows).drop i = [] :=
        List.drop_eq_nil_iff.mpr (by simp [htLen, hrLen, hi'])
      rw [hdrop, List.flatten_nil, List.nil_append]
      have harr : arr = rows.flatten.toArray := by
        apply Array.ext (by simp [hsz, hflatLen, total])
        intro t ht1 ht2
        have ht' : t < i * rowLen := by rw [hi']; exact Nat.lt_of_lt_of_eq ht1 hsz
        have hp := hpre t ht'
        simp only [List.take_of_length_le (show rows.length ≤ i by omega)] at hp
        simpa using hp
      exact ⟨ev, arr, 1, .whileFalse (by simp [evalExpr, evalBinOp, hI, hC, hi', hCntW, h1W]),
        by simp, harr, fun _ _ _ _ _ => rfl⟩
    | succ d ih =>
      intro ev arr hi hsz hA hC hR hCur hI hpre
      have hi_lt : i < cnt := by omega
      have hc : evalExpr W ev (.bin .less (.var iV) (.var cntV)) = some 1 := by
        simp [evalExpr, evalBinOp, hI, hC, show i < W by omega, hCntW, h1W, hi_lt]
      have hzipLen : (List.zipWith List.cons tags rows).length = cnt := by simp [htLen, hrLen]
      have hdrop : (List.zipWith List.cons tags rows).drop i =
          (tags[i]'(by omega) :: rows[i]'(by omega)) :: (List.zipWith List.cons tags rows).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]; simp
      let tag := tags[i]'(by omega)
      let row := rows[i]'(by omega)
      have htagW : tag < W := hTagsW tag (List.getElem_mem _)
      have hrowLen : row.length = rowLen := hEach row (List.getElem_mem _)
      let tail := ((List.zipWith List.cons tags rows).drop (i + 1)).flatten ++ rest
      let e1 := ev.set tmpV tag
      let e2 := e1.set jV 0
      have r1 : Exec procs W (.readIn tmpV)
          ⟨ev, st.heap ++ [arr], ((List.zipWith List.cons tags rows).drop i).flatten ++ rest, st.outStream⟩
          ⟨e1, st.heap ++ [arr], row ++ tail, st.outStream⟩ 1 :=
        .readIn _ (by simp only [hdrop, List.flatten_cons, List.cons_append, List.append_assoc, tag, row, tail]) htagW
      have r2 : Exec procs W (.setVar jV (.lit 0))
          ⟨e1, st.heap ++ [arr], row ++ tail, st.outStream⟩
          ⟨e2, st.heap ++ [arr], row ++ tail, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, show 0 < W by omega])
      have hbaseB : i * rowLen + rowLen ≤ total := by
        have : (i + 1) * rowLen ≤ cnt * rowLen := Nat.mul_le_mul_right rowLen (by omega)
        dsimp only [total]; nlinarith
      obtain ⟨e3, arr1, kIn, hInEx, hkIn, hsz1, hlt1, hge1, hcur1, hpresIn⟩ :=
        hInner (i * rowLen) row tail 0 e2 arr (Nat.zero_le _) hrowLen hbaseB hsz
          (by simp [e2, e1, Env.set_ne _ _ h3, Env.set_ne _ _ h4, hA])
          (by simp [e2, e1, Env.set_ne _ _ h13, Env.set_ne _ _ h14, hR])
          (by simp [e2, e1, Env.set_ne _ _ h16, Env.set_ne _ _ h17, hCur])
          (by simp [e2]) (hValsW row (List.getElem_mem _))
      simp only [List.drop_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add] at hInEx hkIn hlt1 hge1
      have he3_i : e3 iV = i := by
        rw [hpresIn iV h15.symm h18 h19]; simp [e2, e1, Env.set_ne _ _ h18, Env.set_ne _ _ h19, hI]
      let e4 := e3.set iV (i + 1)
      have r3 : Exec procs W (.setVar iV (.bin .add (.var iV) (.lit 1)))
          ⟨e3, st.heap ++ [arr1], tail, st.outStream⟩ ⟨e4, st.heap ++ [arr1], tail, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, he3_i, show i < W by omega, h1W, show i + 1 < W by omega])
      have hpre1 : ∀ t (ht : t < (i + 1) * rowLen),
          arr1[t]'(Nat.lt_of_lt_of_le ht (hsz1.symm ▸ Nat.mul_le_mul_right rowLen hi_lt)) =
          (rows.take (i + 1)).flatten[t]'(by rw [htakeLen (i + 1) hi_lt]; exact ht) := by
        intro t ht
        have htk : rows.take (i + 1) = rows.take i ++ [row] := List.take_succ_eq_append_getElem (by omega)
        have htl_i : (rows.take i).flatten.length = i * rowLen := htakeLen i hi
        have hfl : (rows.take (i + 1)).flatten = (rows.take i).flatten ++ row := by
          rw [htk, List.flatten_append, List.flatten_singleton]
        by_cases hlt : t < i * rowLen
        · have ht_tot : t < total := Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_right rowLen hi_lt)
          rw [hlt1 t ht_tot hlt, hpre t hlt]
          simp only [hfl, List.getElem_append_left (by omega : t < (rows.take i).flatten.length)]
        · have hlt2 : t < i * rowLen + rowLen := by nlinarith
          have hge := hge1 (t - i * rowLen) (by omega)
          simp only [show i * rowLen + (t - i * rowLen) = t by omega] at hge
          rw [hge]; simp only [hfl, List.getElem_append_right (by omega : (rows.take i).flatten.length ≤ t), htl_i]
      obtain ⟨ev', arr', kRec, hRec, hkRec, harr', hpresRec⟩ :=
        ih (i + 1) (by omega) e4 arr1 (by omega) hsz1
          (by simp [e4, Env.set_ne _ _ h2]; rw [hpresIn arrV h1 h3 h4]; simp [e2, e1, Env.set_ne _ _ h3, Env.set_ne _ _ h4, hA])
          (by simp [e4, Env.set_ne _ _ h7]; rw [hpresIn cntV h6 h8 h9]; simp [e2, e1, Env.set_ne _ _ h8, Env.set_ne _ _ h9, hC])
          (by simp [e4, Env.set_ne _ _ h12]; rw [hpresIn rowLenV h11 h13 h14]; simp [e2, e1, Env.set_ne _ _ h13, Env.set_ne _ _ h14, hR])
          (by simp [e4, Env.set_ne _ _ h15, hcur1]; ring) (by simp [e4]) hpre1
      refine ⟨ev', arr', _, .whileTrue hc (by decide) (.seq r1 (.seq r2 (.seq hInEx r3))) hRec,
        ?_, harr', fun z hz1 hz2 hz3 hz4 => ?_⟩
      · have hmul : (d + 1) * (5 * rowLen + 5) = d * (5 * rowLen + 5) + (5 * rowLen + 5) := by ring
        clear * - hmul hkIn hkRec; omega
      · rw [hpresRec z hz1 hz2 hz3 hz4]; simp only [e4, Env.set_ne _ _ hz2]
        rw [hpresIn z hz1 hz3 hz4]; simp [e2, e1, Env.set_ne _ _ hz3, Env.set_ne _ _ hz4]
  obtain ⟨ev', arr', kOut, hOut, hkOut, harr', hpresOut⟩ :=
    hOuter 0 e3 a0 (Nat.zero_le _) (by simp [a0])
      (by simp [e3, e2, e1, Env.set_ne _ _ h2, Env.set_ne _ _ h1])
      (by simp [e3, e2, e1, Env.set_ne _ _ h7, Env.set_ne _ _ h6, Env.set_ne _ _ h5, hCnt])
      (by simp [e3, e2, e1, Env.set_ne _ _ h12, Env.set_ne _ _ h11, Env.set_ne _ _ h10, hRow])
      (by simp [e3, e2, Env.set_ne _ _ h15]) (by simp [e3]) (fun t ht => by omega)
  simp only [List.drop_zero, Nat.sub_zero, harr'] at hOut hkOut
  refine ⟨ev', _, .seq s1 (.seq s2 (.seq s3 (by rw [hIn]; exact hOut))), ?_, ?_, ?_⟩
  · have : cnt * (5 * rowLen + 5) + total = 5 * cnt + 6 * (cnt * rowLen) := by dsimp only [total]; ring
    omega
  · rw [hpresOut arrV h1 h2 h3 h4]; simp [e3, e2, e1, Env.set_ne _ _ h2, Env.set_ne _ _ h1, b]
  · intro z hz1 hz2 hz3 hz4 hz5
    rw [hpresOut z hz2 hz3 hz4 hz5]; simp [e3, e2, e1, Env.set_ne _ _ hz3, Env.set_ne _ _ hz2, Env.set_ne _ _ hz1]

/-! ## 2. `computeCommBitsStmt_exec` -/

private theorem computeCommBitsStmt_exec {W n m k U eps : ℕ} (bits : Budget)
    {env : Env} {heap : FullHeap}
    (hN : env vN = n) (hM : env vM = m) (hK : env vK = k) (hU : env vU = U) (hEps : env vEps = eps)
    (heps1 : 1 ≤ eps) (hepsU : eps ≤ U) (hk1 : 1 ≤ k)
    (hB : let pExp := 4 * (U / eps + 1) * (Nat.clog 2 (m + 2) + 1)
          let Nv := 2 + k + k * n + k * m + U
          let Rv := 2 * max Nv pExp
          let clP := Nat.clog 2 pExp
          let sz := ((k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1) * pExp * 2
          let logS := Nat.clog 2 Rv + 1
          let rVal := bits.factor * sz * logS ^ bits.degree
          2 * Rv + 4 * sz + 4 * logS ^ bits.degree + 4 * bits.factor + rVal + 20 < W) :
    let pExp := 4 * (U / eps + 1) * (Nat.clog 2 (m + 2) + 1)
    let Nv := 2 + k + k * n + k * m + U
    let Rv := 2 * max Nv pExp
    let clP := Nat.clog 2 pExp
    let sz := ((k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1) * pExp * 2
    let logS := Nat.clog 2 Rv + 1
    let rVal := bits.factor * sz * logS ^ bits.degree
    ∃ env' steps,
      Exec [] W (computeCommBitsStmt bits) ⟨env, heap, [], []⟩ ⟨env', heap, [], []⟩ steps ∧
      steps ≤ (if bits.factor = 0 then 1 else 4 * (Nat.clog 2 (m + 2) + Nat.clog 2 pExp + Nat.clog 2 Rv) + 2 * bits.degree + 40) ∧
      env' vBits = rVal ∧
      (∀ z, z ≠ vArg → z ≠ vClM → z ≠ vPExp → z ≠ vClP → z ≠ vNval → z ≠ vRval →
        z ≠ vClR → z ≠ vPowR → z ≠ vSize → z ≠ vBits → z ≠ vIdx → z ≠ vTmp → env' z = env z) := by
  dsimp only
  set pExp := 4 * (U / eps + 1) * (Nat.clog 2 (m + 2) + 1)
  set Nv := 2 + k + k * n + k * m + U
  set Rv := 2 * max Nv pExp
  set clP := Nat.clog 2 pExp
  set sz := ((k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1) * pExp * 2
  set logS := Nat.clog 2 Rv + 1
  set rVal := bits.factor * sz * logS ^ bits.degree
  change 2 * Rv + 4 * sz + 4 * logS ^ bits.degree + 4 * bits.factor + rVal + 20 < W at hB
  by_cases hbf : bits.factor = 0
  · unfold computeCommBitsStmt; rw [if_pos hbf, if_pos hbf]
    refine ⟨env.set vBits 0, 1, .setVar _ (by simp [evalExpr, show 0 < W by omega]), le_rfl,
      by simp [rVal, hbf], fun z _ _ _ _ _ _ _ _ _ h10 _ _ => by simp [Env.set_ne _ _ h10]⟩
  · unfold computeCommBitsStmt; rw [if_neg hbf, if_neg hbf]
    have h1W : 1 < W := by omega
    have hkn_le : k * n ≤ Nv := by dsimp only [Nv]; omega
    have hkm_le : k * m ≤ Nv := by dsimp only [Nv]; omega
    have hn_le : n ≤ Nv := (Nat.le_mul_of_pos_left n hk1).trans hkn_le
    have hk_le : k ≤ Nv := by dsimp only [Nv]; omega
    have hm_le : m ≤ Nv := (Nat.le_mul_of_pos_left m hk1).trans hkm_le
    have hU_le : U ≤ Nv := by dsimp only [Nv]; omega
    have hNv_le : Nv ≤ Rv := by dsimp only [Rv]; omega
    have hp_le : pExp ≤ Rv := by dsimp only [Rv]; omega
    have hclM_le : Nat.clog 2 (m + 2) ≤ m + 2 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    have hclP_le : clP ≤ pExp :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    have hclR_le : Nat.clog 2 Rv ≤ Rv :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    have hp1 : 1 ≤ pExp := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
    have hq_le : U / eps ≤ U := Nat.div_le_self U eps
    have hq1_le : (U / eps + 1) * (Nat.clog 2 (m + 2) + 1) ≤ pExp := by
      calc (U / eps + 1) * (Nat.clog 2 (m + 2) + 1) ≤ 4 * ((U / eps + 1) * (Nat.clog 2 (m + 2) + 1)) :=
            Nat.le_mul_of_pos_left _ (by decide)
        _ = pExp := by dsimp only [pExp]; ring
    let e1 := env.set vArg (m + 2)
    have s1 : Exec [] W (.setVar vArg (.bin .add (.var vM) (.lit 2))) ⟨env, heap, [], []⟩ ⟨e1, heap, [], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, hM, show m < W by omega, show 2 < W by omega, show m + 2 < W by omega])
    obtain ⟨e2, k2, s2, hk2, hclM2, hp2⟩ := computeClog2'_exec (procs := []) (W := W)
      (xV := vArg) (resV := vClM) (curV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (x := m + 2)
      (st := ⟨e1, heap, [], []⟩) (by omega) (by simp [e1]) (by omega) (by omega)
    have he2_other : ∀ z, z ≠ vArg → z ≠ vClM → z ≠ vIdx → z ≠ vTmp → e2 z = env z := fun z h1' h2' h3' h4' => by
      rw [hp2 z h2' h3' h4']; simp [e1, Env.set_ne _ _ h1']
    let e3 := e2.set vPExp pExp
    have s3 : Exec [] W (.setVar vPExp (.bin .mul (.lit 4)
        (.bin .mul (.bin .add (.bin .div (.var vU) (.var vEps)) (.lit 1))
          (.bin .add (.var vClM) (.lit 1))))) ⟨e2, heap, [], []⟩ ⟨e3, heap, [], []⟩ 1 :=
      .setVar _ (by
        have heq_p : 4 * ((U / eps + 1) * (Nat.clog 2 (m + 2) + 1)) = pExp := by dsimp only [pExp]; ring
        simp [evalExpr, evalBinOp, he2_other vU (by decide) (by decide) (by decide) (by decide),
          he2_other vEps (by decide) (by decide) (by decide) (by decide), hU, hEps, hclM2,
          show 4 < W by omega, h1W, show U < W by omega, show eps < W by omega,
          show U / eps + 1 < W by omega,
          show Nat.clog 2 (m + 2) < W by omega, show Nat.clog 2 (m + 2) + 1 < W by omega,
          show (U / eps + 1) * (Nat.clog 2 (m + 2) + 1) < W by omega, heq_p, show pExp < W by omega])
    obtain ⟨e4, k4, s4, hk4, hclP4, hp4⟩ := computeClog2'_exec (procs := []) (W := W)
      (xV := vPExp) (resV := vClP) (curV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (x := pExp)
      (st := ⟨e3, heap, [], []⟩) (by omega) (by simp [e3]) (by omega) (by omega)
    have he4_other : ∀ z, z ≠ vArg → z ≠ vClM → z ≠ vPExp → z ≠ vClP → z ≠ vIdx → z ≠ vTmp → e4 z = env z :=
      fun z h1' h2' h3' h4' h5' h6' => by
        rw [hp4 z h4' h5' h6']; simp only [e3, Env.set_ne _ _ h3']; exact he2_other z h1' h2' h5' h6'
    have he4_pExp : e4 vPExp = pExp := by rw [hp4 vPExp (by decide) (by decide) (by decide)]; simp [e3]
    let e5 := e4.set vNval Nv
    have s5 : Exec [] W (.setVar vNval (.bin .add
        (.bin .add (.bin .add (.lit 2) (.var vK)) (.bin .mul (.var vK) (.var vN)))
        (.bin .add (.bin .mul (.var vK) (.var vM)) (.var vU)))) ⟨e4, heap, [], []⟩ ⟨e5, heap, [], []⟩ 1 :=
      .setVar _ (by
        have hNv_eq : 2 + k + k * n + (k * m + U) = Nv := by dsimp only [Nv]; omega
        simp [evalExpr, evalBinOp,
          he4_other vK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          he4_other vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          he4_other vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          he4_other vU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hK, hN, hM, hU, show 2 < W by omega, show k < W by omega, show n < W by omega,
          show m < W by omega, show U < W by omega, show 2 + k < W by omega, show k * n < W by omega,
          show k * m < W by omega, show 2 + k + k * n < W by omega, show k * m + U < W by omega,
          hNv_eq, show Nv < W by omega])
    let e6 := e5.set vRval Rv
    have s6 : Exec [] W (.ifThenElse (.bin .less (.var vNval) (.var vPExp))
        (.setVar vRval (.bin .mul (.lit 2) (.var vPExp)))
        (.setVar vRval (.bin .mul (.lit 2) (.var vNval)))) ⟨e5, heap, [], []⟩ ⟨e6, heap, [], []⟩ 2 := by
      have he5_n : e5 vNval = Nv := by simp [e5]
      have he5_p : e5 vPExp = pExp := by simp [e5, Env.set_ne _ _ (by decide : vPExp ≠ vNval), he4_pExp]
      by_cases hlt : Nv < pExp
      · have hR_eq : 2 * pExp = Rv := by dsimp only [Rv]; rw [max_eq_right (by omega)]
        refine .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, he5_n, he5_p, show Nv < W by omega,
          show pExp < W by omega, h1W, hlt]) (by decide)
          (.setVar _ (by simp [evalExpr, evalBinOp, he5_p, show 2 < W by omega, show pExp < W by omega,
            hR_eq, show Rv < W by omega]))
      · have hR_eq : 2 * Nv = Rv := by dsimp only [Rv]; rw [max_eq_left (by omega)]
        refine .ifFalse (by simp [evalExpr, evalBinOp, he5_n, he5_p, show Nv < W by omega,
          show pExp < W by omega, show 0 < W by omega, h1W, hlt])
          (.setVar _ (by simp [evalExpr, evalBinOp, he5_n, show 2 < W by omega, show Nv < W by omega,
            hR_eq, show Rv < W by omega]))
    obtain ⟨e7, k7, s7, hk7, hclR7, hp7⟩ := computeClog2'_exec (procs := []) (W := W)
      (xV := vRval) (resV := vClR) (curV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (x := Rv)
      (st := ⟨e6, heap, [], []⟩) (by omega) (by simp [e6]) (by omega) (by omega)
    let e8 := e7.set vArg logS
    have s8 : Exec [] W (.setVar vArg (.bin .add (.var vClR) (.lit 1))) ⟨e7, heap, [], []⟩ ⟨e8, heap, [], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, hclR7, h1W, show Nat.clog 2 Rv < W by omega,
        show Nat.clog 2 Rv + 1 < W by omega, logS])
    have hlogS_pos : 0 < logS := by dsimp only [logS]; omega
    have hlogS_W : logS < W := by dsimp only [logS]; omega
    obtain ⟨e9, k9, s9, hk9, hpow9, hp9⟩ := computePowConst_exec (procs := []) (W := W)
      (baseV := vArg) (resV := vPowR) (by decide) bits.degree (b := logS) (st := ⟨e8, heap, [], []⟩)
      (by omega) (by simp [e8]) hlogS_W (by omega)
    have he9_other : ∀ z, z ≠ vArg → z ≠ vClM → z ≠ vPExp → z ≠ vClP → z ≠ vNval → z ≠ vRval →
        z ≠ vClR → z ≠ vPowR → z ≠ vIdx → z ≠ vTmp → e9 z = env z :=
      fun z h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' => by
        rw [hp9 z h8']; simp only [e8, Env.set_ne _ _ h1']
        rw [hp7 z h7' h9' h10']; simp only [e6, Env.set_ne _ _ h6', e5, Env.set_ne _ _ h5']
        exact he4_other z h1' h2' h3' h4' h9' h10'
    have he9_clP : e9 vClP = clP := by
      rw [hp9 vClP (by decide)]; simp only [e8, Env.set_ne _ _ (by decide : vClP ≠ vArg)]
      rw [hp7 vClP (by decide) (by decide) (by decide)]
      simp [e6, e5, Env.set_ne _ _ (by decide : vClP ≠ vRval), Env.set_ne _ _ (by decide : vClP ≠ vNval), hclP4, clP]
    have he9_pExp : e9 vPExp = pExp := by
      rw [hp9 vPExp (by decide)]; simp only [e8, Env.set_ne _ _ (by decide : vPExp ≠ vArg)]
      rw [hp7 vPExp (by decide) (by decide) (by decide)]
      simp [e6, e5, Env.set_ne _ _ (by decide : vPExp ≠ vRval), Env.set_ne _ _ (by decide : vPExp ≠ vNval), he4_pExp]
    have hbr_le : (k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1 ≤ sz := by
      have : ((k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1) * 1 * 1 ≤ sz :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1) (by decide)
      omega
    have hsz2_le : ((k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1) * pExp ≤ sz := by
      dsimp only [sz]; omega
    let e10 := e9.set vSize sz
    have s10 : Exec [] W (.setVar vSize (.bin .mul (.bin .mul (.bin .add
        (.bin .add (.bin .add (.var vK) (.bin .mul (.var vK) (.var vN)))
          (.bin .mul (.bin .mul (.var vK) (.var vM)) (.bin .add (.var vClP) (.lit 5))))
        (.bin .add (.bin .mul (.var vM) (.bin .add (.var vClP) (.lit 5))) (.lit 1)))
      (.var vPExp)) (.lit 2))) ⟨e9, heap, [], []⟩ ⟨e10, heap, [], []⟩ 1 :=
      .setVar _ (by
        have hkm_cl : k * m * (clP + 5) ≤ sz := (by omega : k * m * (clP + 5) ≤ (k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1).trans hbr_le
        have hm_cl : m * (clP + 5) ≤ sz := (by omega : m * (clP + 5) ≤ (k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1).trans hbr_le
        have hkn_add : (k + k * n) + k * m * (clP + 5) ≤ sz := (by omega : (k + k * n) + k * m * (clP + 5) ≤ (k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1).trans hbr_le
        have hm_add : m * (clP + 5) + 1 ≤ sz := (by omega : m * (clP + 5) + 1 ≤ (k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1).trans hbr_le
        have hsum_eq : (k + k * n + k * m * (clP + 5)) + (m * (clP + 5) + 1) =
            (k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1 := by omega
        simp [evalExpr, evalBinOp,
          he9_other vK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          he9_other vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          he9_other vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hK, hN, hM, he9_clP, he9_pExp, h1W, show 2 < W by omega, show 5 < W by omega,
          show k < W by omega, show n < W by omega, show m < W by omega, show k * n < W by omega,
          show k + k * n < W by omega, show k * m < W by omega, show clP < W by omega,
          show clP + 5 < W by omega, show k * m * (clP + 5) < W by omega, show m * (clP + 5) < W by omega,
          show (k + k * n) + k * m * (clP + 5) < W by omega, show m * (clP + 5) + 1 < W by omega,
          hsum_eq, show ((k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1) < W by omega,
          show pExp < W by omega, show ((k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1) * pExp < W by omega,
          show ((k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1) * pExp * 2 = sz from rfl,
          show sz < W by omega])
    let e11 := e10.set vBits rVal
    have s11 : Exec [] W (.setVar vBits (.bin .mul (.bin .mul (.lit bits.factor) (.var vSize)) (.var vPowR)))
        ⟨e10, heap, [], []⟩ ⟨e11, heap, [], []⟩ 1 :=
      .setVar _ (by
        have hbfsz : bits.factor * sz ≤ rVal := by
          have : 1 ≤ logS ^ bits.degree := Nat.pow_pos hlogS_pos
          dsimp only [rVal]; exact Nat.le_mul_of_pos_right _ this
        simp [evalExpr, evalBinOp, e10, Env.set_ne _ _ (by decide : vPowR ≠ vSize), hpow9,
          show bits.factor < W by omega, show sz < W by omega,
          show bits.factor * sz < W by omega, show logS ^ bits.degree < W by omega, show rVal < W by omega, rVal])
    refine ⟨e11, _, .seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s5 (.seq s6 (.seq s7 (.seq s8 (.seq s9 (.seq s10 s11))))))))),
      by omega, by simp [e11], fun z h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' h11' h12' => by
        simp only [e11, Env.set_ne _ _ h10', e10, Env.set_ne _ _ h9']
        exact he9_other z h1' h2' h3' h4' h5' h6' h7' h8' h11' h12'⟩

/-! ## 3. Helper indexing and integer balance lemmas -/

private theorem int_balance_iff (inP inN : ℕ) (d : ℤ) :
    ((inP : ℤ) - (inN : ℤ) = d) ↔
      (((if d < 0 then 1 else 0) = 0 ∧ inP = inN + d.natAbs) ∨
       ((if d < 0 then 1 else 0) ≠ 0 ∧ inP + d.natAbs = inN)) := by
  by_cases hd : d < 0 <;> simp [hd] <;> omega

private theorem demRow_length {n : ℕ} (g : Fin n → ℤ) :
    (List.ofFn fun u : Fin n => [if g u < 0 then 1 else 0, (g u).natAbs]).flatten.length = 2 * n := by
  rw [List.length_flatten, List.map_ofFn]
  have hc : (List.length ∘ fun u : Fin n => [if g u < 0 then 1 else 0, (g u).natAbs]) = fun _ => 2 := by funext _; rfl
  have hr : (List.ofFn fun _ : Fin n => 2) = List.replicate n 2 := by
    apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
  rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega

private theorem demFlat_length {k n : ℕ} (dem : Fin k → Fin n → ℤ) :
    (List.ofFn fun j : Fin k => (List.ofFn fun u : Fin n => [if dem j u < 0 then 1 else 0, (dem j u).natAbs]).flatten).flatten.length =
      k * (2 * n) := by
  rw [List.length_flatten, List.map_ofFn]
  have hmap : (List.ofFn (List.length ∘ fun j : Fin k =>
      (List.ofFn fun u : Fin n => [if dem j u < 0 then 1 else 0, (dem j u).natAbs]).flatten)) =
      List.replicate k (2 * n) := by
    apply List.ext_getElem (by simp)
    intro j hj _
    simp only [List.getElem_ofFn, Function.comp_def, List.getElem_replicate, demRow_length]
  rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem demRow_getElem {n : ℕ} (g : Fin n → ℤ) (v : ℕ) (hv : v < n) :
    ((List.ofFn fun u : Fin n => [if g u < 0 then 1 else 0, (g u).natAbs]).flatten)[2 * v]'(by rw [demRow_length]; omega) =
      (if g ⟨v, hv⟩ < 0 then 1 else 0) ∧
    ((List.ofFn fun u : Fin n => [if g u < 0 then 1 else 0, (g u).natAbs]).flatten)[2 * v + 1]'(by rw [demRow_length]; omega) =
      (g ⟨v, hv⟩).natAbs := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append]
    cases v with
    | zero => simp
    | succ v' =>
      have h := ih (fun u => g u.succ) v' (by omega)
      constructor
      · simp only [show 2 * (v' + 1) = (2 * v' + 1) + 1 by omega, List.getElem_cons_succ]; exact h.1
      · simp only [show 2 * (v' + 1) + 1 = (2 * v' + 2) + 1 by omega, List.getElem_cons_succ]; exact h.2

private theorem demFlat_getElem {k n : ℕ} (dem : Fin k → Fin n → ℤ)
    (i : ℕ) (hi : i < k) (v : ℕ) (hv : v < n) :
    let rows := List.ofFn fun j : Fin k => (List.ofFn fun u : Fin n => [if dem j u < 0 then 1 else 0, (dem j u).natAbs]).flatten
    rows.flatten.length = k * (2 * n) ∧
    rows.flatten[2 * (i * n + v)]'(by rw [demFlat_length]; nlinarith) = (if dem ⟨i, hi⟩ ⟨v, hv⟩ < 0 then 1 else 0) ∧
    rows.flatten[2 * (i * n + v) + 1]'(by rw [demFlat_length]; nlinarith) = (dem ⟨i, hi⟩ ⟨v, hv⟩).natAbs := by
  refine ⟨demFlat_length dem, ?_, ?_⟩
  all_goals
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      simp only [List.ofFn_succ, List.flatten_cons]
      have hrl0 : ((List.ofFn fun u : Fin n => [if dem 0 u < 0 then 1 else 0, (dem 0 u).natAbs]).flatten).length = 2 * n :=
        demRow_length (dem 0)
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add]
        rw [List.getElem_append_left (by omega)]
        first | exact (demRow_getElem (dem 0) v hv).1 | exact (demRow_getElem (dem 0) v hv).2
      | succ i' =>
        rw [List.getElem_append_right (by rw [hrl0]; nlinarith)]
        have h := ih (fun j => dem j.succ) i' (by omega)
        have hsub1 : 2 * ((i' + 1) * n + v) - 2 * n = 2 * (i' * n + v) := by
          have : 2 * ((i' + 1) * n + v) = 2 * (i' * n + v) + 2 * n := by ring
          omega
        have hsub2 : 2 * ((i' + 1) * n + v) + 1 - 2 * n = 2 * (i' * n + v) + 1 := by
          have : 2 * ((i' + 1) * n + v) + 1 = 2 * (i' * n + v) + 1 + 2 * n := by ring
          omega
        first
        | (simp only [hrl0, hsub1]; exact h)
        | (simp only [hrl0, hsub2]; exact h)

private theorem startFlat_length {k m : ℕ} (st : Fin k → Fin m → ℕ) :
    (List.ofFn fun j : Fin k => List.ofFn (st j)).flatten.length = k * m := by
  rw [List.length_flatten, List.map_ofFn]
  have hc : (List.length ∘ fun j : Fin k => List.ofFn (st j)) = fun _ => m := by funext _; simp
  have hr : (List.ofFn fun _ : Fin k => m) = List.replicate k m := by
    apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
  rw [hc, hr, List.sum_replicate, smul_eq_mul]

private theorem startFlat_getElem {k m : ℕ} (st : Fin k → Fin m → ℕ)
    (i : ℕ) (hi : i < k) (e : ℕ) (he : e < m) :
    let rows := List.ofFn fun j : Fin k => List.ofFn (st j)
    rows.flatten.length = k * m ∧
    rows.flatten[i * m + e]'(by rw [startFlat_length]; nlinarith) = st ⟨i, hi⟩ ⟨e, he⟩ := by
  refine ⟨startFlat_length st, ?_⟩
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    simp only [List.ofFn_succ, List.flatten_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [List.getElem_append_left (by simp; omega)]; simp
    | succ i' =>
      rw [List.getElem_append_right (by simp; nlinarith)]
      have h := ih (fun j => st j.succ) i' (by omega)
      have hsub : (i' + 1) * m + e - m = i' * m + e := by
        have : (i' + 1) * m + e = i' * m + e + m := by ring
        omega
      simpa [hsub] using h

private theorem epFlat_length {n m : ℕ} (tail head : Fin m → Fin n) :
    (List.ofFn fun j : Fin m => [(tail j).val, (head j).val]).flatten.length = 2 * m := by
  rw [List.length_flatten, List.map_ofFn]
  have hc : (List.length ∘ fun j : Fin m => [(tail j).val, (head j).val]) = fun _ => 2 := by funext _; rfl
  have hr : (List.ofFn fun _ : Fin m => 2) = List.replicate m 2 := by
    apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
  rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega

private theorem epFlat_getElem {n m : ℕ} (tail head : Fin m → Fin n) (e : ℕ) (he : e < m) :
    (List.ofFn fun j : Fin m => [(tail j).val, (head j).val]).flatten[2 * e]'(by rw [epFlat_length]; omega) =
      (tail ⟨e, he⟩).val ∧
    (List.ofFn fun j : Fin m => [(tail j).val, (head j).val]).flatten[2 * e + 1]'(by rw [epFlat_length]; omega) =
      (head ⟨e, he⟩).val := by
  induction m generalizing e with
  | zero => omega
  | succ m ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append]
    cases e with
    | zero => simp
    | succ e' =>
      have h := ih (fun j => tail j.succ) (fun j => head j.succ) e' (by omega)
      constructor
      · simpa [show 2 * (e' + 1) = (2 * e' + 1) + 1 by omega] using h.1
      · simpa [show 2 * (e' + 1) + 1 = (2 * e' + 2) + 1 by omega] using h.2

/-! ## 4. `checkCommFlowStmt_exec` -/

set_option maxHeartbeats 3200000 in
-- Nested commodity/vertex/edge flow-checking and max-tracking loop execution proof.
private theorem checkCommFlowStmt_exec {W n m k B : ℕ}
    {tail head : Fin m → Fin n} {dem : Fin k → Fin n → ℤ} {start : Fin k → Fin m → ℕ}
    {epF capL demF startF : List ℕ} {env0 : Env} {mv0 : ℕ}
    (hW : (m + 2) * B + 2 * k * n + k * m + 4 * n + 4 * m + 2 * k + 20 < W)
    (hmv0B : env0 vValid = 1 → mv0 ≤ B)
    (hStB : ∀ i e, start i e ≤ B)
    (hDemB : ∀ i v, (dem i v).natAbs ≤ B)
    (hep_eq : epF = (List.ofFn fun e : Fin m => [(tail e).val, (head e).val]).flatten)
    (hdem_eq : demF = (List.ofFn fun i : Fin k => (List.ofFn fun v : Fin n => [if dem i v < 0 then 1 else 0, (dem i v).natAbs]).flatten).flatten)
    (hst_eq : startF = (List.ofFn fun i : Fin k => List.ofFn (start i)).flatten)
    (hN : env0 vN = n) (hM : env0 vM = m) (hK : env0 vK = k)
    (hEpA : env0 vEpA = 0) (hDemA : env0 vDemA = 2) (hStA : env0 vStA = 3)
    (hMv0 : env0 vMval = mv0)
    (hVal01 : env0 vValid = 0 ∨ env0 vValid = 1) :
    ∃ env' inP inN steps,
      Exec [] W checkCommFlowStmt ⟨env0, [epF.toArray, capL.toArray, demF.toArray, startF.toArray], [], []⟩
        ⟨env', [epF.toArray, capL.toArray, demF.toArray, startF.toArray, inP, inN], [], []⟩ steps ∧
      steps ≤ 2 * n + k * (20 * n + 18 * m + 12) + 8 ∧
      (env' vValid = 0 ∨ env' vValid = 1) ∧
      (env' vValid = 1 ↔ env0 vValid = 1 ∧
        (∀ i e, 1 ≤ start i e) ∧
        (∀ i v, ((∑ e : Fin m, if head e = v then start i e else 0 : ℕ) : ℤ) -
                ((∑ e : Fin m, if tail e = v then start i e else 0 : ℕ) : ℤ) = dem i v)) ∧
      (env' vValid = 1 →
        env' vMval = max mv0 (max (sSup (Set.range fun p : Fin k × Fin n => (dem p.1 p.2).natAbs))
                                  (sSup (Set.range fun p : Fin k × Fin m => start p.1 p.2)))) ∧
      (∀ z, z ≠ vInP → z ≠ vInN → z ≠ vI → z ≠ vJ → z ≠ vPos → z ≠ vA → z ≠ vB → z ≠ vC →
        z ≠ vTmp → z ≠ vValid → z ≠ vMval → env' z = env0 z) := by
  have h1W : 1 < W := by omega
  have hBW : B < W := by have : B ≤ (m + 2) * B := Nat.le_mul_of_pos_left B (by omega); omega
  have hepLen : epF.length = 2 * m := hep_eq ▸ epFlat_length tail head
  have hflatEp : ∀ (e : ℕ) (he : e < m),
      epF[2 * e]'(by omega) = (tail ⟨e, he⟩).val ∧ epF[2 * e + 1]'(by omega) = (head ⟨e, he⟩).val := fun e he => by
    subst hep_eq; exact epFlat_getElem tail head e he
  let baseH : FullHeap := [epF.toArray, capL.toArray, demF.toArray, startF.toArray]
  let zArr := Array.replicate n 0
  let e1 := env0.set vInP 4
  let e2 := e1.set vInN 5
  let e3 := e2.set vI 0
  have s1 : Exec [] W (.alloc vInP (.var vN) (.lit 0)) ⟨env0, baseH, [], []⟩ ⟨e1, baseH ++ [zArr], [], []⟩ (n + 1) :=
    .alloc _ (by simp [evalExpr, hN, show n < W by omega]) (by simp [evalExpr, show 0 < W by omega]) (by simp [baseH]; omega)
  have s2 : Exec [] W (.alloc vInN (.var vN) (.lit 0)) ⟨e1, baseH ++ [zArr], [], []⟩ ⟨e2, baseH ++ [zArr, zArr], [], []⟩ (n + 1) := by
    have h := Exec.alloc (procs := []) (W := W) (dst := vInN) (lenE := .var vN) (initE := .lit 0) (len := n) (init := 0)
      ⟨e1, baseH ++ [zArr], [], []⟩ (by simp [evalExpr, e1, hN, show n < W by omega])
      (by simp [evalExpr, show 0 < W by omega]) (by simp [baseH]; omega)
    simpa [baseH, e2, zArr] using h
  have s3 : Exec [] W (.setVar vI (.lit 0)) ⟨e2, baseH ++ [zArr, zArr], [], []⟩ ⟨e3, baseH ++ [zArr, zArr], [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  -- Helper 1: zeroing loop for `inP` and `inN`
  have hZeroLoop : ∀ (j : ℕ) (ev : Env) (aP aN : Array ℕ) (hj : j ≤ n) (hsP : aP.size = n) (hsN : aN.size = n),
      ev vN = n → ev vInP = 4 → ev vInN = 5 → ev vJ = j →
      (∀ u (hu : u < j), aP[u]'(by omega) = 0 ∧ aN[u]'(by omega) = 0) →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.var vJ) (.var vN))
          (.seq (.store (.var vInP) (.var vJ) (.lit 0))
            (.seq (.store (.var vInN) (.var vJ) (.lit 0))
              (.setVar vJ (.bin .add (.var vJ) (.lit 1))))))
          ⟨ev, baseH ++ [aP, aN], [], []⟩ ⟨ev', baseH ++ [zArr, zArr], [], []⟩ steps ∧
        steps = 4 * (n - j) + 1 ∧ (∀ z, z ≠ vJ → ev' z = ev z) := by
    intro j
    induction hrem : n - j generalizing j with
    | zero =>
      intro ev aP aN hj hsP hsN hNe _ _ hJe hz
      have hj' : j = n := by omega
      have hP : aP = zArr := Array.ext (by simp [zArr, hsP]) (fun u hu _ => by simp [zArr, (hz u (by omega)).1])
      have hN' : aN = zArr := Array.ext (by simp [zArr, hsN]) (fun u hu _ => by simp [zArr, (hz u (by omega)).2])
      rw [hP, hN']
      exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hJe, hNe, hj', show n < W by omega, h1W]),
        by simp, fun _ _ => rfl⟩
    | succ d ih =>
      intro ev aP aN hj hsP hsN hNe hP4 hN5 hJe hz
      have hj_lt : j < n := by omega
      have hc : evalExpr W ev (.bin .less (.var vJ) (.var vN)) = some 1 := by
        simp [evalExpr, evalBinOp, hJe, hNe, show j < W by omega, show n < W by omega, h1W, hj_lt]
      let aP1 := aP.set j 0 (by omega); let aN1 := aN.set j 0 (by omega)
      have t1 : Exec [] W (.store (.var vInP) (.var vJ) (.lit 0))
          ⟨ev, baseH ++ [aP, aN], [], []⟩ ⟨ev, baseH ++ [aP1, aN], [], []⟩ 1 := by
        have h := Exec.store (procs := []) (W := W) (blkE := .var vInP) (idxE := .var vJ) (valE := .lit 0)
          (b := 4) (idx := j) (v := 0) (a := aP) ⟨ev, baseH ++ [aP, aN], [], []⟩
          (by simp [evalExpr, hP4, show 4 < W by omega]) (by simp [evalExpr, hJe, show j < W by omega])
          (by simp [evalExpr, show 0 < W by omega]) rfl (by omega)
        simpa [baseH, aP1] using h
      have t2 : Exec [] W (.store (.var vInN) (.var vJ) (.lit 0))
          ⟨ev, baseH ++ [aP1, aN], [], []⟩ ⟨ev, baseH ++ [aP1, aN1], [], []⟩ 1 := by
        have h := Exec.store (procs := []) (W := W) (blkE := .var vInN) (idxE := .var vJ) (valE := .lit 0)
          (b := 5) (idx := j) (v := 0) (a := aN) ⟨ev, baseH ++ [aP1, aN], [], []⟩
          (by simp [evalExpr, hN5, show 5 < W by omega]) (by simp [evalExpr, hJe, show j < W by omega])
          (by simp [evalExpr, show 0 < W by omega]) rfl (by omega)
        simpa [baseH, aN1] using h
      have t3 : Exec [] W (.setVar vJ (.bin .add (.var vJ) (.lit 1)))
          ⟨ev, baseH ++ [aP1, aN1], [], []⟩ ⟨ev.set vJ (j + 1), baseH ++ [aP1, aN1], [], []⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hJe, show j < W by omega, h1W, show j + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hpres'⟩ := ih (j + 1) (by omega) (ev.set vJ (j + 1)) aP1 aN1 (by omega)
        (by simp [aP1, hsP]) (by simp [aN1, hsN]) (by simp [hNe]) (by simp [hP4]) (by simp [hN5]) (by simp)
        (fun u hu => by
          by_cases hlt : u < j
          · exact ⟨by rw [Array.getElem_set_ne (by omega) (by omega) (by omega)]; exact (hz u hlt).1,
                   by rw [Array.getElem_set_ne (by omega) (by omega) (by omega)]; exact (hz u hlt).2⟩
          · have hueq : u = j := by omega
            subst hueq; simp [aP1, aN1])
      refine ⟨ev', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 t3)) hrec, by omega,
        fun z hz => by rw [hpres' z hz]; simp [Env.set_ne _ _ hz]⟩
  -- Helper 2: edge loop for commodity `i` (checks `1 ≤ start i e`, updates `vMval`, accumulates `inP`, `inN`)
  have hEdgeLoop : ∀ (i : ℕ) (hi : i < k) (mvBase : ℕ) (hmvBaseB : mvBase ≤ B)
      (e : ℕ) (ev : Env) (aP aN : Array ℕ)
      (he : e ≤ m) (hsP : aP.size = n) (hsN : aN.size = n),
      ev vM = m → ev vI = i →
      ev vEpA = 0 → ev vStA = 3 → ev vInP = 4 → ev vInN = 5 → ev vJ = e →
      (ev vValid = 0 ∨ ev vValid = 1) →
      (ev vValid = 1 →
        (∀ j : Fin m, j.val < e → 1 ≤ start ⟨i, hi⟩ j) ∧
        (∀ v : Fin n, aP[v.val]'(by omega) = ∑ j : Fin m, if j.val < e ∧ head j = v then start ⟨i, hi⟩ j else 0) ∧
        (∀ v : Fin n, aN[v.val]'(by omega) = ∑ j : Fin m, if j.val < e ∧ tail j = v then start ⟨i, hi⟩ j else 0) ∧
        mvBase ≤ ev vMval ∧
        (∀ j : Fin m, j.val < e → start ⟨i, hi⟩ j ≤ ev vMval) ∧
        (ev vMval = mvBase ∨ ∃ j : Fin m, j.val < e ∧ ev vMval = start ⟨i, hi⟩ j)) →
      (ev vValid = 0 → env0 vValid = 0 ∨ ¬ ∀ j : Fin m, 1 ≤ start ⟨i, hi⟩ j) →
      ∃ ev' aP' aN' steps,
        Exec [] W (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vJ) (.var vM)))
          (.seq (.setVar vPos (.bin .add (.bin .mul (.var vI) (.var vM)) (.var vJ)))
            (.seq (.load vC (.var vStA) (.var vPos))
              (.seq (.ifThenElse (.bin .le (.lit 1) (.var vC))
                  (.seq (.ifThenElse (.bin .less (.var vMval) (.var vC)) (.setVar vMval (.var vC)) .skip)
                    (.seq (.setVar vPos (.bin .add (.var vJ) (.var vJ)))
                      (.seq (.load vA (.var vEpA) (.var vPos))
                        (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                          (.seq (.load vB (.var vEpA) (.var vPos))
                            (.seq (.load vTmp (.var vInP) (.var vB))
                              (.seq (.store (.var vInP) (.var vB) (.bin .add (.var vTmp) (.var vC)))
                                (.seq (.load vTmp (.var vInN) (.var vA))
                                  (.store (.var vInN) (.var vA) (.bin .add (.var vTmp) (.var vC)))))))))))
                  (.setVar vValid (.lit 0)))
                (.setVar vJ (.bin .add (.var vJ) (.lit 1)))))))
          ⟨ev, baseH ++ [aP, aN], [], []⟩ ⟨ev', baseH ++ [aP', aN'], [], []⟩ steps ∧
        steps ≤ 18 * (m - e) + 1 ∧ ∃ (hsP' : aP'.size = n) (hsN' : aN'.size = n),
        (ev' vValid = 0 ∨ ev' vValid = 1) ∧
        (ev' vValid = 1 →
          (∀ j : Fin m, 1 ≤ start ⟨i, hi⟩ j) ∧
          (∀ v : Fin n, aP'[v.val]'(by omega) = ∑ j : Fin m, if head j = v then start ⟨i, hi⟩ j else 0) ∧
          (∀ v : Fin n, aN'[v.val]'(by omega) = ∑ j : Fin m, if tail j = v then start ⟨i, hi⟩ j else 0) ∧
          mvBase ≤ ev' vMval ∧
          (∀ j : Fin m, start ⟨i, hi⟩ j ≤ ev' vMval) ∧
          (ev' vMval = mvBase ∨ ∃ j : Fin m, ev' vMval = start ⟨i, hi⟩ j)) ∧
        (ev' vValid = 0 → env0 vValid = 0 ∨ ev vValid = 0 ∨ ¬ ∀ j : Fin m, 1 ≤ start ⟨i, hi⟩ j) ∧
        (∀ z, z ≠ vJ → z ≠ vPos → z ≠ vA → z ≠ vB → z ≠ vC → z ≠ vTmp → z ≠ vValid → z ≠ vMval → ev' z = ev z) := by
    intro i hi mvBase hmvBaseB e
    induction hrem : m - e generalizing e with
    | zero =>
      intro ev aP aN he hsP hsN hMe _ _ _ _ _ hJe hv01 hv1 hv0
      have he' : e = m := by clear * - hrem he; omega
      have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vJ) (.var vM))) = some 0 := by
        rcases hv01 with h0 | h1
        · simp [evalExpr, evalBinOp, h0, hJe, hMe, he', show m < W by omega, show 0 < W by omega, h1W]
        · simp [evalExpr, evalBinOp, h1, hJe, hMe, he', show m < W by omega, h1W]
      refine ⟨ev, aP, aN, 1, .whileFalse hc, by omega, hsP, hsN, hv01, ?_, fun h => Or.inr (Or.inl h),
        fun _ _ _ _ _ _ _ _ _ => rfl⟩
      intro h1; obtain ⟨hb, hP, hN', hmv1, hmv2, hmv3⟩ := hv1 h1
      exact ⟨fun j => hb j (by omega), fun v => by rw [hP v]; simp [he', Fin.isLt],
        fun v => by rw [hN' v]; simp [he', Fin.isLt], hmv1, fun j => hmv2 j (by omega),
        hmv3.imp id (fun ⟨j, _, hj⟩ => ⟨j, hj⟩)⟩
    | succ d ih =>
      intro ev aP aN he hsP hsN hMe hIe hEp hSt hP4 hN5 hJe hv01 hv1 hv0
      have he_lt : e < m := by clear * - hrem he; omega
      rcases hv01 with h0 | h1
      · have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vJ) (.var vM))) = some 0 := by
          simp [evalExpr, evalBinOp, h0, hJe, hMe, show e < W by omega, show m < W by omega, show 0 < W by omega, h1W, he_lt]
        exact ⟨ev, aP, aN, 1, .whileFalse hc, by omega, hsP, hsN, Or.inl h0, fun h => by omega,
          fun _ => Or.inr (Or.inl h0), fun _ _ _ _ _ _ _ _ _ => rfl⟩
      · have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vJ) (.var vM))) = some 1 := by
          simp [evalExpr, evalBinOp, h1, hJe, hMe, show e < W by omega, show m < W by omega, h1W, he_lt]
        obtain ⟨hbPrev, hPPrev, hNPrev, hmv1, hmv2, hmv3⟩ := hv1 h1
        have hstG := startFlat_getElem start i hi e he_lt
        dsimp only at hstG
        let c := start ⟨i, hi⟩ ⟨e, he_lt⟩
        have hcB : c ≤ B := hStB ⟨i, hi⟩ ⟨e, he_lt⟩
        have hcW : c < W := by omega
        have hmvB : ev vMval ≤ B := by
          rcases hmv3 with hmEq | ⟨j, _, hmEq⟩
          · omega
          · rw [hmEq]; exact hStB ⟨i, hi⟩ j
        have hmvW : ev vMval < W := by omega
        have him_lt : i * m + e < k * m := by nlinarith
        have him_le : i * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
        let ev1 := ev.set vPos (i * m + e)
        let ev2 := ev1.set vC c
        have t1 : Exec [] W (.setVar vPos (.bin .add (.bin .mul (.var vI) (.var vM)) (.var vJ)))
            ⟨ev, baseH ++ [aP, aN], [], []⟩ ⟨ev1, baseH ++ [aP, aN], [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hIe, hMe, hJe, show i < W by omega,
            show m < W by omega, show e < W by omega, show i * m < W by omega, show i * m + e < W by omega])
        have t2 : Exec [] W (.load vC (.var vStA) (.var vPos))
            ⟨ev1, baseH ++ [aP, aN], [], []⟩ ⟨ev2, baseH ++ [aP, aN], [], []⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := vC) (blkE := .var vStA) (idxE := .var vPos)
            (b := 3) (idx := i * m + e) (a := startF.toArray) ⟨ev1, baseH ++ [aP, aN], [], []⟩
            (by simp [evalExpr, ev1, hSt, show 3 < W by omega])
            (by simp [evalExpr, ev1, show i * m + e < W by omega])
            rfl (by rw [List.size_toArray, hst_eq, startFlat_length]; exact him_lt)
            (by simp only [List.getElem_toArray, hst_eq, hstG.2]; exact hcW)
          simpa [ev2, hst_eq, hstG.2, c] using h
        by_cases hok : 1 ≤ c
        · have hepG := hflatEp e he_lt
          let u := tail ⟨e, he_lt⟩; let v := head ⟨e, he_lt⟩
          have huW : u.val < W := by have := u.isLt; omega
          have hvW : v.val < W := by have := v.isLt; omega
          have hsumBound : ∀ (arr : Array ℕ) (f : Fin m → Fin n) (hszA : arr.size = n),
              (∀ w : Fin n, arr[w.val]'(by omega) = ∑ j : Fin m, if j.val < e ∧ f j = w then start ⟨i, hi⟩ j else 0) →
              ∀ w : Fin n, arr[w.val]'(by omega) ≤ e * B := by
            intro arr f hszA hf w
            rw [hf w]
            calc (∑ j : Fin m, if j.val < e ∧ f j = w then start ⟨i, hi⟩ j else 0)
                ≤ ∑ j : Fin m, if j.val < e then B else 0 :=
                  Finset.sum_le_sum fun j _ => by
                    split_ifs with h1' h2'
                    · exact hStB ⟨i, hi⟩ j
                    · exact absurd h1'.1 h2'
                    · exact Nat.zero_le _
                    · exact le_rfl
              _ = ((Finset.univ.filter fun j : Fin m => j.val < e).card) * B := by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
              _ ≤ e * B := Nat.mul_le_mul_right _ (by
                  have hsub : (Finset.univ.filter fun j : Fin m => j.val < e).image Fin.val ⊆ Finset.range e := by
                    intro x hx; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                    obtain ⟨j, hj, rfl⟩ := hx; simp [hj]
                  calc (Finset.univ.filter fun j : Fin m => j.val < e).card
                      = ((Finset.univ.filter fun j : Fin m => j.val < e).image Fin.val).card :=
                        (Finset.card_image_of_injective _ Fin.val_injective).symm
                    _ ≤ (Finset.range e).card := Finset.card_le_card hsub
                    _ = e := Finset.card_range e)
          have haP_v_le : aP[v.val]'(by omega) ≤ e * B := hsumBound aP head hsP hPPrev v
          have haN_u_le : aN[u.val]'(by omega) ≤ e * B := hsumBound aN tail hsN hNPrev u
          have heB : e * B ≤ m * B := Nat.mul_le_mul_right _ (by omega)
          have haddP_W : aP[v.val]'(by omega) + c < W := by nlinarith
          have haddN_W : aN[u.val]'(by omega) + c < W := by nlinarith
          -- Update `vMval := max (ev vMval) c`
          have hev2_mv : ev2 vMval = ev vMval := by simp [ev2, ev1]
          have hev2_c : ev2 vC = c := by simp [ev2]
          have hUpdM : ∃ ev2',
              Exec [] W (.ifThenElse (.bin .less (.var vMval) (.var vC)) (.setVar vMval (.var vC)) .skip)
                ⟨ev2, baseH ++ [aP, aN], [], []⟩ ⟨ev2', baseH ++ [aP, aN], [], []⟩ 2 ∧
              ev2' vMval = max (ev vMval) c ∧ (∀ z, z ≠ vMval → ev2' z = ev2 z) := by
            by_cases hlt : ev vMval < c
            · refine ⟨ev2.set vMval c, .ifTrue (v := 1)
                (by simp [evalExpr, evalBinOp, hev2_mv, hev2_c, hmvW, hcW, h1W, hlt]) (by decide)
                (.setVar _ (by simp [evalExpr, hev2_c, hcW])),
                by simp [Nat.max_eq_right (le_of_lt hlt)], fun z hz => Env.set_ne _ _ hz⟩
            · refine ⟨ev2, .ifFalse
                (by simp [evalExpr, evalBinOp, hev2_mv, hev2_c, hmvW, hcW, h1W, hlt]) (.skip _),
                by rw [hev2_mv, Nat.max_eq_left (Nat.le_of_not_lt hlt)], fun _ _ => rfl⟩
          obtain ⟨ev2', b0, hev2'_mv, hev2'_oth⟩ := hUpdM
          let ev3 := ev2'.set vPos (e + e)
          let ev4 := ev3.set vA u.val
          let ev5 := ev4.set vPos (e + e + 1)
          let ev6 := ev5.set vB v.val
          let ev7 := ev6.set vTmp (aP[v.val]'(by omega))
          let aP1 := aP.set v.val (aP[v.val]'(by omega) + c) (by omega)
          let ev8 := ev7.set vTmp (aN[u.val]'(by omega))
          let aN1 := aN.set u.val (aN[u.val]'(by omega) + c) (by omega)
          let ev9 := ev8.set vJ (e + 1)
          have b1 : Exec [] W (.setVar vPos (.bin .add (.var vJ) (.var vJ))) ⟨ev2', baseH ++ [aP, aN], [], []⟩ ⟨ev3, baseH ++ [aP, aN], [], []⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, hev2'_oth vJ (by decide), ev2, ev1, hJe, show e < W by omega, show e + e < W by omega])
          have b2 : Exec [] W (.load vA (.var vEpA) (.var vPos)) ⟨ev3, baseH ++ [aP, aN], [], []⟩ ⟨ev4, baseH ++ [aP, aN], [], []⟩ 1 := by
            have h := Exec.load (procs := []) (W := W) (dst := vA) (blkE := .var vEpA) (idxE := .var vPos)
              (b := 0) (idx := 2 * e) (a := epF.toArray) ⟨ev3, baseH ++ [aP, aN], [], []⟩
              (by simp [evalExpr, ev3, hev2'_oth vEpA (by decide), ev2, ev1, hEp, show 0 < W by omega])
              (by simp [evalExpr, ev3, show e + e = 2 * e by omega, show 2 * e < W by omega])
              rfl (by rw [List.size_toArray, hepLen]; omega)
              (by simp only [List.getElem_toArray, hepG.1]; exact huW)
            simpa [ev4, hepG.1, u] using h
          have b3 : Exec [] W (.setVar vPos (.bin .add (.var vPos) (.lit 1))) ⟨ev4, baseH ++ [aP, aN], [], []⟩ ⟨ev5, baseH ++ [aP, aN], [], []⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, ev4, ev3, show e + e < W by omega, h1W, show e + e + 1 < W by omega])
          have b4 : Exec [] W (.load vB (.var vEpA) (.var vPos)) ⟨ev5, baseH ++ [aP, aN], [], []⟩ ⟨ev6, baseH ++ [aP, aN], [], []⟩ 1 := by
            have h := Exec.load (procs := []) (W := W) (dst := vB) (blkE := .var vEpA) (idxE := .var vPos)
              (b := 0) (idx := 2 * e + 1) (a := epF.toArray) ⟨ev5, baseH ++ [aP, aN], [], []⟩
              (by simp [evalExpr, ev5, ev4, ev3, hev2'_oth vEpA (by decide), ev2, ev1, hEp, show 0 < W by omega])
              (by simp [evalExpr, ev5, show e + e + 1 = 2 * e + 1 by omega, show 2 * e + 1 < W by omega])
              rfl (by rw [List.size_toArray, hepLen]; omega)
              (by simp only [List.getElem_toArray, hepG.2]; exact hvW)
            simpa [ev6, hepG.2, v] using h
          have b5 : Exec [] W (.load vTmp (.var vInP) (.var vB)) ⟨ev6, baseH ++ [aP, aN], [], []⟩ ⟨ev7, baseH ++ [aP, aN], [], []⟩ 1 := by
            have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vInP) (idxE := .var vB)
              (b := 4) (idx := v.val) (a := aP) ⟨ev6, baseH ++ [aP, aN], [], []⟩
              (by simp [evalExpr, ev6, ev5, ev4, ev3, hev2'_oth vInP (by decide), ev2, ev1, hP4, show 4 < W by omega])
              (by simp [evalExpr, ev6, hvW]) (by simp [baseH]) (by omega) (by omega)
            simpa [ev7] using h
          have b6 : Exec [] W (.store (.var vInP) (.var vB) (.bin .add (.var vTmp) (.var vC)))
              ⟨ev7, baseH ++ [aP, aN], [], []⟩ ⟨ev7, baseH ++ [aP1, aN], [], []⟩ 1 := by
            have h := Exec.store (procs := []) (W := W) (blkE := .var vInP) (idxE := .var vB)
              (valE := .bin .add (.var vTmp) (.var vC))
              (b := 4) (idx := v.val) (v := aP[v.val]'(by omega) + c) (a := aP)
              ⟨ev7, baseH ++ [aP, aN], [], []⟩
              (by simp [evalExpr, ev7, ev6, ev5, ev4, ev3, hev2'_oth vInP (by decide), ev2, ev1, hP4, show 4 < W by omega])
              (by simp [evalExpr, ev7, ev6, hvW])
              (by simp [evalExpr, evalBinOp, ev7, ev6, ev5, ev4, ev3, hev2'_oth vC (by decide), ev2,
                show aP[v.val]'(by omega) < W by omega, hcW, haddP_W])
              (by simp [baseH]) (by omega)
            simpa [baseH, aP1] using h
          have b7 : Exec [] W (.load vTmp (.var vInN) (.var vA)) ⟨ev7, baseH ++ [aP1, aN], [], []⟩ ⟨ev8, baseH ++ [aP1, aN], [], []⟩ 1 := by
            have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vInN) (idxE := .var vA)
              (b := 5) (idx := u.val) (a := aN) ⟨ev7, baseH ++ [aP1, aN], [], []⟩
              (by simp [evalExpr, ev7, ev6, ev5, ev4, ev3, hev2'_oth vInN (by decide), ev2, ev1, hN5, show 5 < W by omega])
              (by simp [evalExpr, ev7, ev6, ev5, ev4, huW]) (by simp [baseH]) (by omega) (by omega)
            simpa [ev8] using h
          have b8 : Exec [] W (.store (.var vInN) (.var vA) (.bin .add (.var vTmp) (.var vC)))
              ⟨ev8, baseH ++ [aP1, aN], [], []⟩ ⟨ev8, baseH ++ [aP1, aN1], [], []⟩ 1 := by
            have h := Exec.store (procs := []) (W := W) (blkE := .var vInN) (idxE := .var vA)
              (valE := .bin .add (.var vTmp) (.var vC))
              (b := 5) (idx := u.val) (v := aN[u.val]'(by omega) + c) (a := aN)
              ⟨ev8, baseH ++ [aP1, aN], [], []⟩
              (by simp [evalExpr, ev8, ev7, ev6, ev5, ev4, ev3, hev2'_oth vInN (by decide), ev2, ev1, hN5, show 5 < W by omega])
              (by simp [evalExpr, ev8, ev7, ev6, ev5, ev4, huW])
              (by simp [evalExpr, evalBinOp, ev8, ev7, ev6, ev5, ev4, ev3, hev2'_oth vC (by decide), ev2,
                show aN[u.val]'(by omega) < W by omega, hcW, haddN_W])
              (by simp [baseH]) (by omega)
            simpa [baseH, aN1] using h
          have t3 : Exec [] W (.ifThenElse (.bin .le (.lit 1) (.var vC)) _ (.setVar vValid (.lit 0)))
              ⟨ev2, baseH ++ [aP, aN], [], []⟩ ⟨ev8, baseH ++ [aP1, aN1], [], []⟩ 11 :=
            .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, ev2, hok, h1W, hcW]) (by decide)
              (.seq b0 (.seq b1 (.seq b2 (.seq b3 (.seq b4 (.seq b5 (.seq b6 (.seq b7 b8))))))))
          have t4 : Exec [] W (.setVar vJ (.bin .add (.var vJ) (.lit 1)))
              ⟨ev8, baseH ++ [aP1, aN1], [], []⟩ ⟨ev9, baseH ++ [aP1, aN1], [], []⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, ev8, ev7, ev6, ev5, ev4, ev3, hev2'_oth vJ (by decide), ev2, ev1, hJe,
              show e < W by omega, h1W, show e + 1 < W by omega])
          have hstepSum : ∀ (f : Fin m → Fin n) (a : Array ℕ) (w : Fin n) (hszA : a.size = n),
              (∀ w' : Fin n, a[w'.val]'(by omega) = ∑ j : Fin m, if j.val < e ∧ f j = w' then start ⟨i, hi⟩ j else 0) →
              (a.set (f ⟨e, he_lt⟩).val (a[(f ⟨e, he_lt⟩).val]'(by omega) + c) (by omega))[w.val]'(by simp [hszA]) =
              ∑ j : Fin m, if j.val < e + 1 ∧ f j = w then start ⟨i, hi⟩ j else 0 := by
            intro f a w hszA haPrev
            have hsplit : (∑ j : Fin m, if j.val < e + 1 ∧ f j = w then start ⟨i, hi⟩ j else 0) =
                (∑ j : Fin m, if j.val < e ∧ f j = w then start ⟨i, hi⟩ j else 0) +
                (if f ⟨e, he_lt⟩ = w then c else 0) := by
              have hsing : (if f ⟨e, he_lt⟩ = w then c else 0) =
                  ∑ j : Fin m, if j = ⟨e, he_lt⟩ ∧ f j = w then start ⟨i, hi⟩ j else 0 := by
                rw [Finset.sum_eq_single ⟨e, he_lt⟩]
                · simp [c]
                · intro j _ hne; simp [hne]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              rw [hsing, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj1 : j.val < e
              · have hj2 : j.val < e + 1 := by omega
                have hj3 : j ≠ ⟨e, he_lt⟩ := fun h => by rw [h] at hj1; exact Nat.lt_irrefl _ hj1
                simp [hj1, hj2, hj3]
              · by_cases hj2 : j = ⟨e, he_lt⟩
                · subst hj2; simp
                · have hj3 : ¬ j.val < e + 1 := by intro h; apply hj2; exact Fin.ext (show j.val = e by omega)
                  simp [hj1, hj2, hj3]
            rw [hsplit]
            by_cases hw : f ⟨e, he_lt⟩ = w
            · subst hw; simp [haPrev]
            · have hne : (f ⟨e, he_lt⟩).val ≠ w.val := fun h => hw (Fin.ext h)
              rw [Array.getElem_set_ne (by rw [hszA]; exact (f ⟨e, he_lt⟩).isLt) (by rw [hszA]; exact w.isLt) hne]
              simp [hw, haPrev]
          have hev9_mv : ev9 vMval = max (ev vMval) c := by
            simp [ev9, ev8, ev7, ev6, ev5, ev4, ev3, hev2'_mv]
          have hev9_val : ev9 vValid = 1 := by
            simp [ev9, ev8, ev7, ev6, ev5, ev4, ev3, hev2'_oth vValid (by decide), ev2, ev1, h1]
          obtain ⟨ev', aP', aN', k', hrec, hk', hsP', hsN', hv01', hv1', hv0', hpres'⟩ :=
            ih (e + 1) (by clear * - hrem he; omega) ev9 aP1 aN1 (by clear * - he_lt; omega) (by simp [aP1, hsP]) (by simp [aN1, hsN])
              (by simp [ev9, ev8, ev7, ev6, ev5, ev4, ev3, hev2'_oth vM (by decide), ev2, ev1, hMe])
              (by simp [ev9, ev8, ev7, ev6, ev5, ev4, ev3, hev2'_oth vI (by decide), ev2, ev1, hIe])
              (by simp [ev9, ev8, ev7, ev6, ev5, ev4, ev3, hev2'_oth vEpA (by decide), ev2, ev1, hEp])
              (by simp [ev9, ev8, ev7, ev6, ev5, ev4, ev3, hev2'_oth vStA (by decide), ev2, ev1, hSt])
              (by simp [ev9, ev8, ev7, ev6, ev5, ev4, ev3, hev2'_oth vInP (by decide), ev2, ev1, hP4])
              (by simp [ev9, ev8, ev7, ev6, ev5, ev4, ev3, hev2'_oth vInN (by decide), ev2, ev1, hN5])
              (by simp [ev9]) (Or.inr hev9_val)
              (fun _ => ⟨fun j hj => by
                  by_cases hlt : j.val < e
                  · exact hbPrev j hlt
                  · have hj_eq : j = ⟨e, he_lt⟩ := Fin.ext (show j.val = e by omega); rw [hj_eq]; exact hok,
                fun w => hstepSum head aP w hsP hPPrev,
                fun w => hstepSum tail aN w hsN hNPrev,
                by rw [hev9_mv]; exact hmv1.trans (le_max_left _ _),
                fun j hj => by
                  rw [hev9_mv]
                  by_cases hlt : j.val < e
                  · exact (hmv2 j hlt).trans (le_max_left _ _)
                  · have hj_eq : j = ⟨e, he_lt⟩ := Fin.ext (show j.val = e by omega); rw [hj_eq]; exact le_max_right _ _,
                by rw [hev9_mv]
                   rcases max_choice (ev vMval) c with hmL | hmR
                   · rw [hmL]; exact hmv3.imp id (fun ⟨j, hj, hjeq⟩ => ⟨j, by omega, hjeq⟩)
                   · rw [hmR]; exact Or.inr ⟨⟨e, he_lt⟩, Nat.lt_succ_self e, rfl⟩⟩)
              (fun h => by rw [hev9_val] at h; omega)
          refine ⟨ev', aP', aN', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 (.seq t3 t4))) hrec,
            by omega, hsP', hsN', hv01', hv1', fun h => by
              rcases hv0' h with ha | hb | hc'
              · exact Or.inl ha
              · rw [hev9_val] at hb; omega
              · exact Or.inr (Or.inr hc'),
            fun z h1' h2' h3' h4' h5' h6' h7' h8' => by
              rw [hpres' z h1' h2' h3' h4' h5' h6' h7' h8']
              simp [ev9, ev8, ev7, ev6, ev5, ev4, ev3, hev2'_oth z h8', ev2, ev1, Env.set_ne _ _ h1',
                Env.set_ne _ _ h2', Env.set_ne _ _ h3', Env.set_ne _ _ h4', Env.set_ne _ _ h5', Env.set_ne _ _ h6']⟩
        · have hcB : evalExpr W ev2 (.bin .le (.lit 1) (.var vC)) = some 0 := by
            simp [evalExpr, evalBinOp, ev2, hok, h1W, hcW, show 0 < W by omega]
          let ev3 := ev2.set vValid 0
          let ev4 := ev3.set vJ (e + 1)
          have t4 : Exec [] W (.setVar vJ (.bin .add (.var vJ) (.lit 1)))
              ⟨ev3, baseH ++ [aP, aN], [], []⟩ ⟨ev4, baseH ++ [aP, aN], [], []⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, ev3, ev2, ev1, hJe, show e < W by omega, h1W, show e + 1 < W by omega])
          obtain ⟨ev', aP', aN', k', hrec, hk', hsP', hsN', hv01', hv1', _, hpres'⟩ :=
            ih (e + 1) (by clear * - hrem he; omega) ev4 aP aN (by clear * - he_lt; omega) hsP hsN
              (by simp [ev4, ev3, ev2, ev1, hMe]) (by simp [ev4, ev3, ev2, ev1, hIe])
              (by simp [ev4, ev3, ev2, ev1, hEp]) (by simp [ev4, ev3, ev2, ev1, hSt])
              (by simp [ev4, ev3, ev2, ev1, hP4]) (by simp [ev4, ev3, ev2, ev1, hN5])
              (by simp [ev4]) (Or.inl (by simp [ev4, ev3]))
              (fun h => by simp [ev4, ev3] at h) (fun _ => Or.inr fun hall => hok (hall ⟨e, he_lt⟩))
          refine ⟨ev', aP', aN', _, .whileTrue hc (by decide)
            (.seq t1 (.seq t2 (.seq (.ifFalse hcB (.setVar _ (by simp [evalExpr, show 0 < W by omega]))) t4))) hrec,
            by omega, hsP', hsN', hv01', hv1', fun _ => Or.inr (Or.inr fun hall => hok (hall ⟨e, he_lt⟩)),
            fun z h1' h2' h3' h4' h5' h6' h7' h8' => by
              rw [hpres' z h1' h2' h3' h4' h5' h6' h7' h8']
              simp [ev4, ev3, ev2, ev1, Env.set_ne _ _ h1', Env.set_ne _ _ h2', Env.set_ne _ _ h5', Env.set_ne _ _ h7']⟩
  -- Helper 3: vertex balance loop for commodity `i` (checks balance and updates `vMval`)
  have hVertLoop : ∀ (i : ℕ) (hi : i < k) (mvBase : ℕ) (hmvBaseB : mvBase ≤ B)
      (v : ℕ) (ev : Env) (aP aN : Array ℕ)
      (hv : v ≤ n) (hsP : aP.size = n) (hsN : aN.size = n),
      ev vN = n → ev vI = i →
      ev vDemA = 2 → ev vInP = 4 → ev vInN = 5 → ev vJ = v →
      (ev vValid = 0 ∨ ev vValid = 1) →
      (∀ w : Fin n, aP[w.val]'(by omega) = ∑ j : Fin m, if head j = w then start ⟨i, hi⟩ j else 0) →
      (∀ w : Fin n, aN[w.val]'(by omega) = ∑ j : Fin m, if tail j = w then start ⟨i, hi⟩ j else 0) →
      (ev vValid = 1 → ∀ w : Fin n, aP[w.val]'(by omega) ≤ m * B ∧ aN[w.val]'(by omega) ≤ m * B) →
      (ev vValid = 1 →
        mvBase ≤ ev vMval ∧
        (∀ w : Fin n, w.val < v → (dem ⟨i, hi⟩ w).natAbs ≤ ev vMval) ∧
        (ev vMval = mvBase ∨ ∃ w : Fin n, w.val < v ∧ ev vMval = (dem ⟨i, hi⟩ w).natAbs)) →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vJ) (.var vN)))
          (.seq (.setVar vPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var vI) (.var vN)) (.var vJ))))
            (.seq (.load vA (.var vDemA) (.var vPos))
              (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                (.seq (.load vB (.var vDemA) (.var vPos))
                  (.seq (.load vC (.var vInP) (.var vJ))
                    (.seq (.load vTmp (.var vInN) (.var vJ))
                      (.seq (.ifThenElse
                          (.bin .or
                            (.bin .and (.bin .eq (.var vA) (.lit 0))
                              (.bin .eq (.var vC) (.bin .add (.var vTmp) (.var vB))))
                            (.bin .and (.bin .ne (.var vA) (.lit 0))
                              (.bin .eq (.bin .add (.var vC) (.var vB)) (.var vTmp))))
                          (.ifThenElse (.bin .less (.var vMval) (.var vB)) (.setVar vMval (.var vB)) .skip)
                          (.setVar vValid (.lit 0)))
                        (.setVar vJ (.bin .add (.var vJ) (.lit 1)))))))))))
          ⟨ev, baseH ++ [aP, aN], [], []⟩ ⟨ev', baseH ++ [aP, aN], [], []⟩ steps ∧
        steps ≤ 14 * (n - v) + 1 ∧ (ev' vValid = 0 ∨ ev' vValid = 1) ∧
        (ev' vValid = 1 ↔ ev vValid = 1 ∧ ∀ w : Fin n, v ≤ w.val →
          ((∑ j : Fin m, if head j = w then start ⟨i, hi⟩ j else 0 : ℕ) : ℤ) -
          ((∑ j : Fin m, if tail j = w then start ⟨i, hi⟩ j else 0 : ℕ) : ℤ) = dem ⟨i, hi⟩ w) ∧
        (ev' vValid = 1 →
          mvBase ≤ ev' vMval ∧
          (∀ w : Fin n, (dem ⟨i, hi⟩ w).natAbs ≤ ev' vMval) ∧
          (ev' vMval = mvBase ∨ ∃ w : Fin n, ev' vMval = (dem ⟨i, hi⟩ w).natAbs)) ∧
        (∀ z, z ≠ vJ → z ≠ vPos → z ≠ vA → z ≠ vB → z ≠ vC → z ≠ vTmp → z ≠ vValid → z ≠ vMval → ev' z = ev z) := by
    intro i hi mvBase hmvBaseB v
    induction hrem : n - v generalizing v with
    | zero =>
      intro ev aP aN hv _ _ hNe _ _ _ _ hJe hv01 _ _ _ hmvPrev
      have hv' : v = n := by omega
      have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vJ) (.var vN))) = some 0 := by
        rcases hv01 with h0 | h1
        · simp [evalExpr, evalBinOp, h0, hJe, hNe, hv', show n < W by omega, show 0 < W by omega, h1W]
        · simp [evalExpr, evalBinOp, h1, hJe, hNe, hv', show n < W by omega, h1W]
      refine ⟨ev, 1, .whileFalse hc, by omega, hv01, ?_, ?_, fun _ _ _ _ _ _ _ _ _ => rfl⟩
      · constructor
        · intro h1; exact ⟨h1, fun w hw => by omega⟩
        · exact fun h => h.1
      · intro h1; obtain ⟨hm1, hm2, hm3⟩ := hmvPrev h1
        exact ⟨hm1, fun w => hm2 w (by omega), hm3.imp id (fun ⟨w, _, hw⟩ => ⟨w, hw⟩)⟩
    | succ d ih =>
      intro ev aP aN hv hsP hsN hNe hIe hDm hP4 hN5 hJe hv01 hPeq hNeq hPNle hmvPrev
      have hv_lt : v < n := by omega
      rcases hv01 with h0 | h1
      · have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vJ) (.var vN))) = some 0 := by
          simp [evalExpr, evalBinOp, h0, hJe, hNe, show v < W by omega, show n < W by omega, show 0 < W by omega, h1W, hv_lt]
        exact ⟨ev, 1, .whileFalse hc, by omega, Or.inl h0, by simp [h0], fun h => by omega,
          fun _ _ _ _ _ _ _ _ _ => rfl⟩
      · have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vJ) (.var vN))) = some 1 := by
          simp [evalExpr, evalBinOp, h1, hJe, hNe, show v < W by omega, show n < W by omega, h1W, hv_lt]
        obtain ⟨hm1, hm2, hm3⟩ := hmvPrev h1
        have hdmG := demFlat_getElem dem i hi v hv_lt
        dsimp only at hdmG
        let a := if dem ⟨i, hi⟩ ⟨v, hv_lt⟩ < 0 then 1 else 0
        let b := (dem ⟨i, hi⟩ ⟨v, hv_lt⟩).natAbs
        have haW : a < W := by dsimp only [a]; split_ifs <;> omega
        have hbB : b ≤ B := hDemB ⟨i, hi⟩ ⟨v, hv_lt⟩
        have hbW : b < W := by omega
        have hmvB : ev vMval ≤ B := by
          rcases hm3 with hmEq | ⟨w, _, hmEq⟩
          · omega
          · rw [hmEq]; exact hDemB ⟨i, hi⟩ w
        have hmvW : ev vMval < W := by omega
        let c := aP[v]'(by omega); let t := aN[v]'(by omega)
        have hPN := hPNle h1 ⟨v, hv_lt⟩
        have hc_le : c ≤ m * B := hPN.1
        have ht_le : t ≤ m * B := hPN.2
        have hcbW : c + b < W := by nlinarith
        have htbW : t + b < W := by nlinarith
        have hin_lt : 2 * (i * n + v) + 1 < k * (2 * n) := by nlinarith
        have h2kn_eq : k * (2 * n) = 2 * k * n := by ring
        have hin_W : 2 * (i * n + v) + 1 < W := by omega
        let ev1 := ev.set vPos (2 * (i * n + v))
        let ev2 := ev1.set vA a
        let ev3 := ev2.set vPos (2 * (i * n + v) + 1)
        let ev4 := ev3.set vB b
        let ev5 := ev4.set vC c
        let ev6 := ev5.set vTmp t
        have t1 : Exec [] W (.setVar vPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var vI) (.var vN)) (.var vJ))))
            ⟨ev, baseH ++ [aP, aN], [], []⟩ ⟨ev1, baseH ++ [aP, aN], [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hIe, hNe, hJe, show 2 < W by omega, show i < W by omega,
            show n < W by omega, show v < W by omega, show i * n < W by omega,
            show i * n + v < W by omega, show 2 * (i * n + v) < W by omega])
        have t2 : Exec [] W (.load vA (.var vDemA) (.var vPos)) ⟨ev1, baseH ++ [aP, aN], [], []⟩ ⟨ev2, baseH ++ [aP, aN], [], []⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := vA) (blkE := .var vDemA) (idxE := .var vPos)
            (b := 2) (idx := 2 * (i * n + v)) (a := demF.toArray) ⟨ev1, baseH ++ [aP, aN], [], []⟩
            (by simp [evalExpr, ev1, hDm, show 2 < W by omega]) (by simp [evalExpr, ev1, show 2 * (i * n + v) < W by omega])
            rfl (by rw [List.size_toArray, hdem_eq, demFlat_length]; omega)
            (by simp only [List.getElem_toArray, hdem_eq, hdmG.2.1]; exact haW)
          simpa [ev2, hdem_eq, hdmG.2.1, a] using h
        have t3 : Exec [] W (.setVar vPos (.bin .add (.var vPos) (.lit 1))) ⟨ev2, baseH ++ [aP, aN], [], []⟩ ⟨ev3, baseH ++ [aP, aN], [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, ev2, ev1, show 2 * (i * n + v) < W by omega, h1W, show 2 * (i * n + v) + 1 < W by omega])
        have t4 : Exec [] W (.load vB (.var vDemA) (.var vPos)) ⟨ev3, baseH ++ [aP, aN], [], []⟩ ⟨ev4, baseH ++ [aP, aN], [], []⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := vB) (blkE := .var vDemA) (idxE := .var vPos)
            (b := 2) (idx := 2 * (i * n + v) + 1) (a := demF.toArray) ⟨ev3, baseH ++ [aP, aN], [], []⟩
            (by simp [evalExpr, ev3, ev2, ev1, hDm, show 2 < W by omega]) (by simp [evalExpr, ev3, show 2 * (i * n + v) + 1 < W by omega])
            rfl (by rw [List.size_toArray, hdem_eq, demFlat_length]; exact hin_lt)
            (by simp only [List.getElem_toArray, hdem_eq, hdmG.2.2]; exact hbW)
          simpa [ev4, hdem_eq, hdmG.2.2, b] using h
        have t5 : Exec [] W (.load vC (.var vInP) (.var vJ)) ⟨ev4, baseH ++ [aP, aN], [], []⟩ ⟨ev5, baseH ++ [aP, aN], [], []⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := vC) (blkE := .var vInP) (idxE := .var vJ)
            (b := 4) (idx := v) (a := aP) ⟨ev4, baseH ++ [aP, aN], [], []⟩
            (by simp [evalExpr, ev4, ev3, ev2, ev1, hP4, show 4 < W by omega])
            (by simp [evalExpr, ev4, ev3, ev2, ev1, hJe, show v < W by omega])
            (by simp [baseH]) (by omega) (by omega)
          simpa [ev5, c] using h
        have t6 : Exec [] W (.load vTmp (.var vInN) (.var vJ)) ⟨ev5, baseH ++ [aP, aN], [], []⟩ ⟨ev6, baseH ++ [aP, aN], [], []⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vInN) (idxE := .var vJ)
            (b := 5) (idx := v) (a := aN) ⟨ev5, baseH ++ [aP, aN], [], []⟩
            (by simp [evalExpr, ev5, ev4, ev3, ev2, ev1, hN5, show 5 < W by omega])
            (by simp [evalExpr, ev5, ev4, ev3, ev2, ev1, hJe, show v < W by omega])
            (by simp [baseH]) (by omega) (by omega)
          simpa [ev6, t] using h
        have hcEq : c = ∑ j : Fin m, if head j = ⟨v, hv_lt⟩ then start ⟨i, hi⟩ j else 0 := hPeq ⟨v, hv_lt⟩
        have htEq : t = ∑ j : Fin m, if tail j = ⟨v, hv_lt⟩ then start ⟨i, hi⟩ j else 0 := hNeq ⟨v, hv_lt⟩
        have hev6_A : ev6 vA = a := by simp [ev6, ev5, ev4, ev3, ev2]
        have hev6_B : ev6 vB = b := by simp [ev6, ev5, ev4]
        have hev6_C : ev6 vC = c := by simp [ev6, ev5]
        have hev6_T : ev6 vTmp = t := by simp [ev6]
        have hev6_mv : ev6 vMval = ev vMval := by simp [ev6, ev5, ev4, ev3, ev2, ev1]
        have hcondEv : evalExpr W ev6 (.bin .or
            (.bin .and (.bin .eq (.var vA) (.lit 0)) (.bin .eq (.var vC) (.bin .add (.var vTmp) (.var vB))))
            (.bin .and (.bin .ne (.var vA) (.lit 0)) (.bin .eq (.bin .add (.var vC) (.var vB)) (.var vTmp)))) =
            some (if (a = 0 ∧ c = t + b) ∨ (a ≠ 0 ∧ c + b = t) then 1 else 0) := by
          simp only [evalExpr, evalBinOp, bind, Option.bind, hev6_A, hev6_B, hev6_C, hev6_T, h1W,
            show 0 < W by omega, haW, hbW, show c < W by omega, show t < W by omega, hcbW, htbW, ↓reduceIte]
          by_cases hA0 : a = 0 <;> by_cases hEq1 : c = t + b <;> by_cases hEq2 : c + b = t <;>
            simp [hA0, hEq1, hEq2]
        have hbalIff : ((a = 0 ∧ c = t + b) ∨ (a ≠ 0 ∧ c + b = t)) ↔
            ((c : ℤ) - (t : ℤ) = dem ⟨i, hi⟩ ⟨v, hv_lt⟩) := (int_balance_iff c t (dem ⟨i, hi⟩ ⟨v, hv_lt⟩)).symm
        by_cases hok : (a = 0 ∧ c = t + b) ∨ (a ≠ 0 ∧ c + b = t)
        · have hokZ : (c : ℤ) - (t : ℤ) = dem ⟨i, hi⟩ ⟨v, hv_lt⟩ := hbalIff.mp hok
          have hcond1 : evalExpr W ev6 (.bin .or
              (.bin .and (.bin .eq (.var vA) (.lit 0)) (.bin .eq (.var vC) (.bin .add (.var vTmp) (.var vB))))
              (.bin .and (.bin .ne (.var vA) (.lit 0)) (.bin .eq (.bin .add (.var vC) (.var vB)) (.var vTmp)))) = some 1 := by
            rw [hcondEv, if_pos hok]
          have hUpd : ∃ ev6',
              Exec [] W (.ifThenElse
                (.bin .or
                  (.bin .and (.bin .eq (.var vA) (.lit 0)) (.bin .eq (.var vC) (.bin .add (.var vTmp) (.var vB))))
                  (.bin .and (.bin .ne (.var vA) (.lit 0)) (.bin .eq (.bin .add (.var vC) (.var vB)) (.var vTmp))))
                (.ifThenElse (.bin .less (.var vMval) (.var vB)) (.setVar vMval (.var vB)) .skip)
                (.setVar vValid (.lit 0))) ⟨ev6, baseH ++ [aP, aN], [], []⟩ ⟨ev6', baseH ++ [aP, aN], [], []⟩ 3 ∧
              ev6' vMval = max (ev vMval) b ∧ (∀ z, z ≠ vMval → ev6' z = ev6 z) := by
            by_cases hlt : ev vMval < b
            · refine ⟨ev6.set vMval b, .ifTrue hcond1 (by decide)
                (.ifTrue (v := 1) (by simp [evalExpr, evalBinOp, hev6_mv, hev6_B, hmvW, hbW, h1W, hlt]) (by decide)
                  (.setVar _ (by simp [evalExpr, hev6_B, hbW]))),
                by simp [Nat.max_eq_right (le_of_lt hlt)], fun z hz => Env.set_ne _ _ hz⟩
            · refine ⟨ev6, .ifTrue hcond1 (by decide)
                (.ifFalse (by simp [evalExpr, evalBinOp, hev6_mv, hev6_B, hmvW, hbW, h1W, hlt]) (.skip _)),
                by rw [hev6_mv, Nat.max_eq_left (Nat.le_of_not_lt hlt)], fun _ _ => rfl⟩
          obtain ⟨ev6', t7, hev6'_mv, hev6'_oth⟩ := hUpd
          let ev7 := ev6'.set vJ (v + 1)
          have t8 : Exec [] W (.setVar vJ (.bin .add (.var vJ) (.lit 1)))
              ⟨ev6', baseH ++ [aP, aN], [], []⟩ ⟨ev7, baseH ++ [aP, aN], [], []⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, hev6'_oth vJ (by decide), ev6, ev5, ev4, ev3, ev2, ev1, hJe,
              show v < W by omega, h1W, show v + 1 < W by omega])
          have hv7 : ev7 vValid = 1 := by simp [ev7, hev6'_oth vValid (by decide), ev6, ev5, ev4, ev3, ev2, ev1, h1]
          have hev7_mv : ev7 vMval = max (ev vMval) b := by simp [ev7, hev6'_mv]
          obtain ⟨ev', k', hrec, hk', hv01', hvIff', hmv', hpres'⟩ := ih (v + 1) (by clear * - hrem hv; omega) ev7 aP aN (by clear * - hv_lt; omega) hsP hsN
            (by simp [ev7, hev6'_oth vN (by decide), ev6, ev5, ev4, ev3, ev2, ev1, hNe])
            (by simp [ev7, hev6'_oth vI (by decide), ev6, ev5, ev4, ev3, ev2, ev1, hIe])
            (by simp [ev7, hev6'_oth vDemA (by decide), ev6, ev5, ev4, ev3, ev2, ev1, hDm])
            (by simp [ev7, hev6'_oth vInP (by decide), ev6, ev5, ev4, ev3, ev2, ev1, hP4])
            (by simp [ev7, hev6'_oth vInN (by decide), ev6, ev5, ev4, ev3, ev2, ev1, hN5])
            (by simp [ev7]) (Or.inr hv7) hPeq hNeq (fun _ => hPNle h1)
            (fun _ => ⟨by rw [hev7_mv]; exact hm1.trans (le_max_left _ _),
              fun w hw => by
                rw [hev7_mv]
                by_cases hlt : w.val < v
                · exact (hm2 w hlt).trans (le_max_left _ _)
                · have hweq : w = ⟨v, hv_lt⟩ := Fin.ext (show w.val = v by omega); rw [hweq]; exact le_max_right _ _,
              by rw [hev7_mv]
                 rcases max_choice (ev vMval) b with hmL | hmR
                 · rw [hmL]; exact hm3.imp id (fun ⟨w, hw, hweq⟩ => ⟨w, by omega, hweq⟩)
                 · rw [hmR]; exact Or.inr ⟨⟨v, hv_lt⟩, Nat.lt_succ_self v, rfl⟩⟩)
          refine ⟨ev', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 (.seq t7 t8))))))) hrec,
            by omega, hv01', ?_, hmv', fun z h1' h2' h3' h4' h5' h6' h7' h8' => by
              rw [hpres' z h1' h2' h3' h4' h5' h6' h7' h8']
              simp [ev7, hev6'_oth z h8', ev6, ev5, ev4, ev3, ev2, ev1, Env.set_ne _ _ h1', Env.set_ne _ _ h2',
                Env.set_ne _ _ h3', Env.set_ne _ _ h4', Env.set_ne _ _ h5', Env.set_ne _ _ h6']⟩
          rw [hvIff', hv7, h1]; simp only [true_and]
          constructor
          · intro hall w hw
            by_cases hgt : v + 1 ≤ w.val
            · exact hall w hgt
            · have hw_eq : w = ⟨v, hv_lt⟩ := Fin.ext (show w.val = v by omega)
              rw [hw_eq, ← hcEq, ← htEq]; exact hokZ
          · intro hall w hw; exact hall w (by omega)
        · let ev7 := ev6.set vValid 0; let ev8 := ev7.set vJ (v + 1)
          have t7 : Exec [] W (.ifThenElse
              (.bin .or
                (.bin .and (.bin .eq (.var vA) (.lit 0)) (.bin .eq (.var vC) (.bin .add (.var vTmp) (.var vB))))
                (.bin .and (.bin .ne (.var vA) (.lit 0)) (.bin .eq (.bin .add (.var vC) (.var vB)) (.var vTmp))))
              (.ifThenElse (.bin .less (.var vMval) (.var vB)) (.setVar vMval (.var vB)) .skip)
              (.setVar vValid (.lit 0)))
              ⟨ev6, baseH ++ [aP, aN], [], []⟩ ⟨ev7, baseH ++ [aP, aN], [], []⟩ 2 :=
            .ifFalse (by rw [hcondEv, if_neg hok]) (.setVar _ (by simp [evalExpr, show 0 < W by omega]))
          have t8 : Exec [] W (.setVar vJ (.bin .add (.var vJ) (.lit 1)))
              ⟨ev7, baseH ++ [aP, aN], [], []⟩ ⟨ev8, baseH ++ [aP, aN], [], []⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, ev7, ev6, ev5, ev4, ev3, ev2, ev1, hJe, show v < W by omega, h1W, show v + 1 < W by omega])
          have hv8 : ev8 vValid = 0 := by simp [ev8, ev7]
          obtain ⟨ev', k', hrec, hk', hv01', hvIff', hmv', hpres'⟩ := ih (v + 1) (by clear * - hrem hv; omega) ev8 aP aN (by clear * - hv_lt; omega) hsP hsN
            (by simp [ev8, ev7, ev6, ev5, ev4, ev3, ev2, ev1, hNe]) (by simp [ev8, ev7, ev6, ev5, ev4, ev3, ev2, ev1, hIe])
            (by simp [ev8, ev7, ev6, ev5, ev4, ev3, ev2, ev1, hDm]) (by simp [ev8, ev7, ev6, ev5, ev4, ev3, ev2, ev1, hP4])
            (by simp [ev8, ev7, ev6, ev5, ev4, ev3, ev2, ev1, hN5]) (by simp [ev8]) (Or.inl hv8) hPeq hNeq
            (fun h => by omega) (fun h => by omega)
          refine ⟨ev', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 (.seq t7 t8))))))) hrec,
            by omega, hv01', ?_, hmv', fun z h1' h2' h3' h4' h5' h6' h7' h8' => by
              rw [hpres' z h1' h2' h3' h4' h5' h6' h7' h8']
              simp [ev8, ev7, ev6, ev5, ev4, ev3, ev2, ev1, Env.set_ne _ _ h1', Env.set_ne _ _ h2',
                Env.set_ne _ _ h3', Env.set_ne _ _ h4', Env.set_ne _ _ h5', Env.set_ne _ _ h6', Env.set_ne _ _ h7']⟩
          rw [hvIff', hv8]; constructor
          · intro h; omega
          · rintro ⟨_, hall⟩; have h1' := hall ⟨v, hv_lt⟩ (le_refl _); rw [← hcEq, ← htEq] at h1'
            exact absurd (hbalIff.mpr h1') hok
  -- Outer loop over commodities `i = 0 .. k - 1`
  let CommOk (i : Fin k) : Prop :=
    (∀ e, 1 ≤ start i e) ∧
    (∀ v, ((∑ e : Fin m, if head e = v then start i e else 0 : ℕ) : ℤ) -
          ((∑ e : Fin m, if tail e = v then start i e else 0 : ℕ) : ℤ) = dem i v)
  let MvInv (i : ℕ) (mv : ℕ) : Prop :=
    mv0 ≤ mv ∧
    (∀ j : Fin k, j.val < i → ∀ e : Fin m, start j e ≤ mv) ∧
    (∀ j : Fin k, j.val < i → ∀ v : Fin n, (dem j v).natAbs ≤ mv) ∧
    (mv = mv0 ∨ (∃ j : Fin k, j.val < i ∧ ∃ e : Fin m, mv = start j e) ∨
      (∃ j : Fin k, j.val < i ∧ ∃ v : Fin n, mv = (dem j v).natAbs))
  have hOuter : ∀ (i : ℕ) (ev : Env) (aP aN : Array ℕ),
      i ≤ k → aP.size = n → aN.size = n →
      ev vN = n → ev vM = m → ev vK = k →
      ev vEpA = 0 → ev vDemA = 2 → ev vStA = 3 → ev vInP = 4 → ev vInN = 5 → ev vI = i →
      (ev vValid = 0 ∨ ev vValid = 1) →
      (ev vValid = 1 ↔ env0 vValid = 1 ∧ ∀ j : Fin k, j.val < i → CommOk j) →
      (ev vValid = 1 → MvInv i (ev vMval)) →
      ∃ ev' aP' aN' steps,
        Exec [] W (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vI) (.var vK)))
          (.seq (.setVar vJ (.lit 0))
            (.seq (.whileLoop (.bin .less (.var vJ) (.var vN))
              (.seq (.store (.var vInP) (.var vJ) (.lit 0))
                (.seq (.store (.var vInN) (.var vJ) (.lit 0))
                  (.setVar vJ (.bin .add (.var vJ) (.lit 1))))))
              (.seq (.setVar vJ (.lit 0))
                (.seq (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vJ) (.var vM)))
                  (.seq (.setVar vPos (.bin .add (.bin .mul (.var vI) (.var vM)) (.var vJ)))
                    (.seq (.load vC (.var vStA) (.var vPos))
                      (.seq (.ifThenElse (.bin .le (.lit 1) (.var vC))
                          (.seq (.ifThenElse (.bin .less (.var vMval) (.var vC)) (.setVar vMval (.var vC)) .skip)
                            (.seq (.setVar vPos (.bin .add (.var vJ) (.var vJ)))
                              (.seq (.load vA (.var vEpA) (.var vPos))
                                (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                                  (.seq (.load vB (.var vEpA) (.var vPos))
                                    (.seq (.load vTmp (.var vInP) (.var vB))
                                      (.seq (.store (.var vInP) (.var vB) (.bin .add (.var vTmp) (.var vC)))
                                        (.seq (.load vTmp (.var vInN) (.var vA))
                                          (.store (.var vInN) (.var vA) (.bin .add (.var vTmp) (.var vC)))))))))))
                          (.setVar vValid (.lit 0)))
                        (.setVar vJ (.bin .add (.var vJ) (.lit 1)))))))
                  (.seq (.setVar vJ (.lit 0))
                    (.seq (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vJ) (.var vN)))
                      (.seq (.setVar vPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var vI) (.var vN)) (.var vJ))))
                        (.seq (.load vA (.var vDemA) (.var vPos))
                          (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                            (.seq (.load vB (.var vDemA) (.var vPos))
                              (.seq (.load vC (.var vInP) (.var vJ))
                                (.seq (.load vTmp (.var vInN) (.var vJ))
                                  (.seq (.ifThenElse
                                      (.bin .or
                                        (.bin .and (.bin .eq (.var vA) (.lit 0))
                                          (.bin .eq (.var vC) (.bin .add (.var vTmp) (.var vB))))
                                        (.bin .and (.bin .ne (.var vA) (.lit 0))
                                          (.bin .eq (.bin .add (.var vC) (.var vB)) (.var vTmp))))
                                      (.ifThenElse (.bin .less (.var vMval) (.var vB)) (.setVar vMval (.var vB)) .skip)
                                      (.setVar vValid (.lit 0)))
                                    (.setVar vJ (.bin .add (.var vJ) (.lit 1)))))))))))
                      (.setVar vI (.bin .add (.var vI) (.lit 1))))))))))
          ⟨ev, baseH ++ [aP, aN], [], []⟩ ⟨ev', baseH ++ [aP', aN'], [], []⟩ steps ∧
        steps ≤ (k - i) * (20 * n + 18 * m + 12) + 1 ∧
        (ev' vValid = 0 ∨ ev' vValid = 1) ∧
        (ev' vValid = 1 ↔ env0 vValid = 1 ∧ ∀ j : Fin k, CommOk j) ∧
        (ev' vValid = 1 → MvInv k (ev' vMval)) ∧
        (∀ z, z ≠ vI → z ≠ vJ → z ≠ vPos → z ≠ vA → z ≠ vB → z ≠ vC → z ≠ vTmp → z ≠ vValid → z ≠ vMval → ev' z = ev z) := by
    intro i
    induction hrem : k - i generalizing i with
    | zero =>
      intro ev aP aN hi _ _ _ _ hKe _ _ _ _ _ hIe hv01 hvIff hmvI
      have hi' : i = k := by omega
      have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vI) (.var vK))) = some 0 := by
        rcases hv01 with h0 | h1
        · simp [evalExpr, evalBinOp, h0, hIe, hKe, hi', show k < W by omega, show 0 < W by omega, h1W]
        · simp [evalExpr, evalBinOp, h1, hIe, hKe, hi', show k < W by omega, h1W]
      refine ⟨ev, aP, aN, 1, .whileFalse hc, by omega, hv01, ?_, fun h => hi' ▸ hmvI h,
        fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
      rw [hvIff]; simp [hi', Fin.isLt]
    | succ d ih =>
      intro ev aP aN hi hsP hsN hNe hMe hKe hEp hDm hSt hP4 hN5 hIe hv01 hvIff hmvI
      have hi_lt : i < k := by omega
      rcases hv01 with h0 | h1
      · have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vI) (.var vK))) = some 0 := by
          simp [evalExpr, evalBinOp, h0, hIe, hKe, show i < W by omega, show k < W by omega, show 0 < W by omega, h1W, hi_lt]
        have hnot : ¬ (env0 vValid = 1 ∧ ∀ j : Fin k, CommOk j) := by
          rintro ⟨hA, hB⟩; have := hvIff.mpr ⟨hA, fun j _ => hB j⟩; omega
        refine ⟨ev, aP, aN, 1, .whileFalse hc, by omega, Or.inl h0,
          ⟨fun h => by omega, fun h => absurd h hnot⟩, fun h => by omega,
          fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
      · have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vI) (.var vK))) = some 1 := by
          simp [evalExpr, evalBinOp, h1, hIe, hKe, show i < W by omega, show k < W by omega, h1W, hi_lt]
        have hmvCur := hmvI h1
        have hmvCurB : ev vMval ≤ B := by
          have hmv0B' : mv0 ≤ B := hmv0B (hvIff.mp h1).1
          rcases hmvCur.2.2.2 with hEq | ⟨j, _, e, hEq⟩ | ⟨j, _, v, hEq⟩
          · omega
          · rw [hEq]; exact hStB j e
          · rw [hEq]; exact hDemB j v
        -- 1. Zero `inP`, `inN`
        have sJ0 : Exec [] W (.setVar vJ (.lit 0)) ⟨ev, baseH ++ [aP, aN], [], []⟩ ⟨ev.set vJ 0, baseH ++ [aP, aN], [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, show 0 < W by omega])
        obtain ⟨evZ, kZ, hZ, hkZ, hpresZ⟩ := hZeroLoop 0 (ev.set vJ 0) aP aN (Nat.zero_le _) hsP hsN
          (by simp [hNe]) (by simp [hP4]) (by simp [hN5]) (by simp) (fun _ hu => by omega)
        simp only [Nat.sub_zero] at hkZ
        -- 2. Edge loop
        have sJ1 : Exec [] W (.setVar vJ (.lit 0)) ⟨evZ, baseH ++ [zArr, zArr], [], []⟩ ⟨evZ.set vJ 0, baseH ++ [zArr, zArr], [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, show 0 < W by omega])
        have hZ_val : evZ vValid = 1 := by rw [hpresZ vValid (by decide)]; simp [h1]
        have hZ_mv : evZ vMval = ev vMval := by rw [hpresZ vMval (by decide)]; simp
        obtain ⟨evE, aP1, aN1, kE, hE, hkE, hsP1, hsN1, hv01E, hv1E, hv0E, hpresE⟩ :=
          hEdgeLoop i hi_lt (ev vMval) hmvCurB 0 (evZ.set vJ 0) zArr zArr (Nat.zero_le _) (by simp [zArr]) (by simp [zArr])
            (by simp [hpresZ vM (by decide), hMe]) (by simp [hpresZ vI (by decide), hIe])
            (by simp [hpresZ vEpA (by decide), hEp]) (by simp [hpresZ vStA (by decide), hSt])
            (by simp [hpresZ vInP (by decide), hP4]) (by simp [hpresZ vInN (by decide), hN5])
            (by simp) (Or.inr (by simp [hZ_val]))
            (fun _ => ⟨fun j hj => by omega, fun v => by simp [zArr], fun v => by simp [zArr],
              by simp [hZ_mv], fun j hj => by omega, Or.inl (by simp [hZ_mv])⟩)
            (fun h => by simp [hZ_val] at h)
        simp only [Nat.sub_zero] at hkE
        -- 3. Vertex loop
        have sJ2 : Exec [] W (.setVar vJ (.lit 0)) ⟨evE, baseH ++ [aP1, aN1], [], []⟩ ⟨evE.set vJ 0, baseH ++ [aP1, aN1], [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, show 0 < W by omega])
        have hVStep : ∃ evV kV,
            Exec [] W (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vJ) (.var vN)))
              (.seq (.setVar vPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var vI) (.var vN)) (.var vJ))))
                (.seq (.load vA (.var vDemA) (.var vPos))
                  (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                    (.seq (.load vB (.var vDemA) (.var vPos))
                      (.seq (.load vC (.var vInP) (.var vJ))
                        (.seq (.load vTmp (.var vInN) (.var vJ))
                          (.seq (.ifThenElse
                              (.bin .or
                                (.bin .and (.bin .eq (.var vA) (.lit 0))
                                  (.bin .eq (.var vC) (.bin .add (.var vTmp) (.var vB))))
                                (.bin .and (.bin .ne (.var vA) (.lit 0))
                                  (.bin .eq (.bin .add (.var vC) (.var vB)) (.var vTmp))))
                              (.ifThenElse (.bin .less (.var vMval) (.var vB)) (.setVar vMval (.var vB)) .skip)
                              (.setVar vValid (.lit 0)))
                            (.setVar vJ (.bin .add (.var vJ) (.lit 1)))))))))))
              ⟨evE.set vJ 0, baseH ++ [aP1, aN1], [], []⟩ ⟨evV, baseH ++ [aP1, aN1], [], []⟩ kV ∧
            kV ≤ 14 * n + 1 ∧ (evV vValid = 0 ∨ evV vValid = 1) ∧
            (evV vValid = 1 ↔ CommOk ⟨i, hi_lt⟩) ∧
            (evV vValid = 1 → MvInv (i + 1) (evV vMval)) ∧
            (∀ z, z ≠ vJ → z ≠ vPos → z ≠ vA → z ≠ vB → z ≠ vC → z ≠ vTmp → z ≠ vValid → z ≠ vMval → evV z = evE z) := by
          rcases hv01E with hvE0 | hvE1
          · have hfail : ¬ CommOk ⟨i, hi_lt⟩ := by
              rintro ⟨hst', _⟩
              rcases hv0E hvE0 with h0' | h0' | hbad
              · have := (hvIff.mp h1).1; omega
              · simp [hZ_val] at h0'
              · exact hbad hst'
            have hcond0 : evalExpr W (evE.set vJ 0) (.bin .and (.var vValid) (.bin .less (.var vJ) (.var vN))) = some 0 := by
              have hNE : evE vN = n := by rw [hpresE vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hpresZ vN (by decide), hNe]
              simp [evalExpr, evalBinOp, hvE0, hNE, show 0 < W by omega, show n < W by omega, h1W]
            exact ⟨evE.set vJ 0, 1, .whileFalse hcond0, by omega, Or.inl (by simp [hvE0]),
              by simp [hvE0, hfail], fun h => by simp [hvE0] at h,
              fun z h1' _ _ _ _ _ _ _ => by simp [Env.set_ne _ _ h1']⟩
          · obtain ⟨hstOk, hP1, hN1, hmvE1, hmvE2, hmvE3⟩ := hv1E hvE1
            have hmvEB : evE vMval ≤ B := by
              rcases hmvE3 with hEq | ⟨e, hEq⟩
              · omega
              · rw [hEq]; exact hStB ⟨i, hi_lt⟩ e
            have hPNb : ∀ w : Fin n, aP1[w.val]'(by omega) ≤ m * B ∧ aN1[w.val]'(by omega) ≤ m * B := by
              intro w; rw [hP1 w, hN1 w]
              have hle : ∀ (P : Fin m → Prop) [DecidablePred P],
                  (∑ j : Fin m, if P j then start ⟨i, hi_lt⟩ j else 0) ≤ m * B := by
                intro P _
                calc (∑ j : Fin m, if P j then start ⟨i, hi_lt⟩ j else 0)
                    ≤ ∑ _ : Fin m, B := Finset.sum_le_sum fun j _ => by
                      split_ifs; · exact hStB ⟨i, hi_lt⟩ j
                      · exact Nat.zero_le _
                  _ = m * B := by simp
              exact ⟨hle _, hle _⟩
            obtain ⟨evV, kV, hV, hkV, hv01V, hvIffV, hmvV, hpresV⟩ :=
              hVertLoop i hi_lt (evE vMval) hmvEB 0 (evE.set vJ 0) aP1 aN1 (Nat.zero_le _) hsP1 hsN1
                (by simp [hpresE vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpresZ vN (by decide), hNe])
                (by simp [hpresE vI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpresZ vI (by decide), hIe])
                (by simp [hpresE vDemA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpresZ vDemA (by decide), hDm])
                (by simp [hpresE vInP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpresZ vInP (by decide), hP4])
                (by simp [hpresE vInN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpresZ vInN (by decide), hN5])
                (by simp) (Or.inr (by simp [hvE1])) hP1 hN1 (fun _ => hPNb)
                (fun _ => ⟨by simp, fun _ hw => by omega, Or.inl (by simp)⟩)
            simp only [Nat.sub_zero] at hkV
            refine ⟨evV, kV, hV, hkV, hv01V, ?_, ?_, fun z h1' h2' h3' h4' h5' h6' h7' h8' => by
              rw [hpresV z h1' h2' h3' h4' h5' h6' h7' h8']; simp [Env.set_ne _ _ h1']⟩
            · rw [hvIffV]; simp [hvE1, CommOk, hstOk]
            · intro hvV1
              obtain ⟨hvM1, hvM2, hvM3⟩ := hmvV hvV1
              refine ⟨hmvCur.1.trans (hmvE1.trans hvM1), fun j hj e => ?_, fun j hj w => ?_, ?_⟩
              · by_cases hlt : j.val < i
                · exact (hmvCur.2.1 j hlt e).trans (hmvE1.trans hvM1)
                · have hjeq : j = ⟨i, hi_lt⟩ := Fin.ext (show j.val = i by omega); rw [hjeq]; exact (hmvE2 e).trans hvM1
              · by_cases hlt : j.val < i
                · exact (hmvCur.2.2.1 j hlt w).trans (hmvE1.trans hvM1)
                · have hjeq : j = ⟨i, hi_lt⟩ := Fin.ext (show j.val = i by omega); rw [hjeq]; exact hvM2 w
              · rcases hvM3 with hEqV | ⟨w, hEqV⟩
                · rw [hEqV]
                  rcases hmvE3 with hEqE | ⟨e, hEqE⟩
                  · rw [hEqE]
                    rcases hmvCur.2.2.2 with h0' | ⟨j, hj, e, hEq⟩ | ⟨j, hj, w, hEq⟩
                    · exact Or.inl h0'
                    · exact Or.inr (Or.inl ⟨j, by omega, e, hEq⟩)
                    · exact Or.inr (Or.inr ⟨j, by omega, w, hEq⟩)
                  · exact Or.inr (Or.inl ⟨⟨i, hi_lt⟩, Nat.lt_succ_self i, e, hEqE⟩)
                · exact Or.inr (Or.inr ⟨⟨i, hi_lt⟩, Nat.lt_succ_self i, w, hEqV⟩)
        obtain ⟨evV, kV, hV, hkV, hv01V, hvIffV, hmvV, hpresV⟩ := hVStep
        have hV_I : evV vI = i := by
          rw [hpresV vI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hpresE vI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          simp [hpresZ vI (by decide), hIe]
        let evNext := evV.set vI (i + 1)
        have sInc : Exec [] W (.setVar vI (.bin .add (.var vI) (.lit 1)))
            ⟨evV, baseH ++ [aP1, aN1], [], []⟩ ⟨evNext, baseH ++ [aP1, aN1], [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hV_I, show i < W by omega, h1W, show i + 1 < W by omega])
        have hNext_pres : ∀ z, z ≠ vI → z ≠ vJ → z ≠ vPos → z ≠ vA → z ≠ vB → z ≠ vC → z ≠ vTmp → z ≠ vValid → z ≠ vMval → evNext z = ev z :=
          fun z h1' h2' h3' h4' h5' h6' h7' h8' h9' => by
            simp only [evNext, Env.set_ne _ _ h1']
            rw [hpresV z h2' h3' h4' h5' h6' h7' h8' h9', hpresE z h2' h3' h4' h5' h6' h7' h8' h9']
            simp only [Env.set_ne _ _ h2']; rw [hpresZ z h2']; simp [Env.set_ne _ _ h2']
        obtain ⟨ev', aP', aN', kRec, hRec, hkRec, hv01', hvIff', hmv', hpres'⟩ :=
          ih (i + 1) (by clear * - hrem hi; omega) evNext aP1 aN1 (by clear * - hi_lt; omega) hsP1 hsN1
            (by rw [hNext_pres vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hNe])
            (by rw [hNext_pres vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMe])
            (by rw [hNext_pres vK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hKe])
            (by rw [hNext_pres vEpA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hEp])
            (by rw [hNext_pres vDemA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hDm])
            (by rw [hNext_pres vStA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hSt])
            (by rw [hNext_pres vInP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hP4])
            (by rw [hNext_pres vInN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hN5])
            (by simp [evNext])
            (by simpa [evNext] using hv01V)
            (by simp only [evNext, Env.set_ne _ _ (by decide : vValid ≠ vI), hvIffV]
                have hprev := hvIff.mp h1
                constructor
                · intro hok; refine ⟨hprev.1, fun j hj => ?_⟩
                  by_cases hlt : j.val < i
                  · exact hprev.2 j hlt
                  · have hjeq : j = ⟨i, hi_lt⟩ := Fin.ext (show j.val = i by omega); rw [hjeq]; exact hok
                · intro hall; exact hall.2 ⟨i, hi_lt⟩ (Nat.lt_succ_self i))
            (fun h => by simp only [evNext, Env.set_ne _ _ (by decide : vMval ≠ vI)]
                         exact hmvV (by simpa [evNext] using h))
        refine ⟨ev', aP', aN', _, .whileTrue hc (by decide)
          (.seq sJ0 (.seq hZ (.seq sJ1 (.seq hE (.seq sJ2 (.seq hV sInc)))))) hRec,
          ?_, hv01', hvIff', hmv', fun z h1' h2' h3' h4' h5' h6' h7' h8' h9' => by
            rw [hpres' z h1' h2' h3' h4' h5' h6' h7' h8' h9']
            exact hNext_pres z h1' h2' h3' h4' h5' h6' h7' h8' h9'⟩
        have hmul : (d + 1) * (20 * n + 18 * m + 12) = d * (20 * n + 18 * m + 12) + (20 * n + 18 * m + 12) := by ring
        clear * - hmul hkZ hkE hkV hkRec; omega
  obtain ⟨ev', aP', aN', kOut, hOut, hkOut, hv01', hvIff', hmv', hpresOut⟩ :=
    hOuter 0 e3 zArr zArr (Nat.zero_le _) (by simp [zArr]) (by simp [zArr])
      (by simp [e3, e2, e1, hN]) (by simp [e3, e2, e1, hM]) (by simp [e3, e2, e1, hK])
      (by simp [e3, e2, e1, hEpA]) (by simp [e3, e2, e1, hDemA]) (by simp [e3, e2, e1, hStA])
      (by simp [e3, e2, e1]) (by simp [e3, e2]) (by simp [e3])
      (by simpa [e3, e2, e1] using hVal01)
      (by simp [e3, e2, e1])
      (fun _ => ⟨by simp [e3, e2, e1, hMv0], fun _ hj => by omega, fun _ hj => by omega,
        Or.inl (by simp [e3, e2, e1, hMv0])⟩)
  simp only [Nat.sub_zero] at hkOut
  refine ⟨ev', aP', aN', _, .seq s1 (.seq s2 (.seq s3 hOut)), by omega, hv01', ?_, ?_,
    fun z h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' h11' => by
      rw [hpresOut z h3' h4' h5' h6' h7' h8' h9' h10' h11']
      simp [e3, e2, e1, Env.set_ne _ _ h3', Env.set_ne _ _ h2', Env.set_ne _ _ h1']⟩
  · rw [hvIff']; constructor
    · rintro ⟨h1, hall⟩; exact ⟨h1, fun i e => (hall i).1 e, fun i v => (hall i).2 v⟩
    · rintro ⟨h1, hst', hbal'⟩; exact ⟨h1, fun i => ⟨hst' i, hbal' i⟩⟩
  · intro hv1
    obtain ⟨hm1, hm2, hm3, hm4⟩ := hmv' hv1
    apply le_antisymm
    · rcases hm4 with h0 | ⟨j, _, e, hEq⟩ | ⟨j, _, v, hEq⟩
      · rw [h0]; exact le_max_left _ _
      · rw [hEq]
        exact ((le_sSup_range (fun p : Fin k × Fin m => start p.1 p.2) (j, e)).trans (le_max_right _ _)).trans
          (le_max_right _ _)
      · rw [hEq]
        exact ((le_sSup_range (fun p : Fin k × Fin n => (dem p.1 p.2).natAbs) (j, v)).trans (le_max_left _ _)).trans
          (le_max_right _ _)
    · exact max_le hm1 (max_le
        (sSup_range_le _ fun p => hm3 p.1 p.1.isLt p.2)
        (sSup_range_le _ fun p => hm2 p.1 p.1.isLt p.2))

/-! ## 5. Emission helpers and `preCommProg_exec` -/

private theorem exec_wl_cons_c {W : ℕ} {a : ℕ} {l l' : List ℕ} {env : Env} {hp : FullHeap} {s : Stmt} {k : ℕ}
    (ha : a < W) (h : Exec [] W s ⟨env, hp, [], l ++ [a]⟩ ⟨env, hp, [], (l ++ [a]) ++ l'⟩ k) :
    Exec [] W (.seq (.writeOut (.lit a)) s) ⟨env, hp, [], l⟩ ⟨env, hp, [], l ++ (a :: l')⟩ (k + 1) := by
  have h1 : Exec [] W (.seq (.writeOut (.lit a)) s) ⟨env, hp, [], l⟩
      ⟨env, hp, [], (l ++ [a]) ++ l'⟩ (1 + k) :=
    .seq (.writeOut _ (by simp [evalExpr, ha])) h
  simpa only [Nat.add_comm 1 k, List.append_assoc, List.singleton_append] using h1

private theorem exec_wl_last_c {W : ℕ} {a : ℕ} {l : List ℕ} {env : Env} {hp : FullHeap} (ha : a < W) :
    Exec [] W (.writeOut (.lit a)) ⟨env, hp, [], l⟩ ⟨env, hp, [], l ++ [a]⟩ 1 :=
  .writeOut _ (by simp [evalExpr, ha])

private theorem emitCommInvalidStmt_exec {W : ℕ} {env : Env} {hp : FullHeap} (hW : 20 < W) :
    Exec [] W emitCommInvalidStmt ⟨env, hp, [], []⟩
      ⟨env, hp, [], [0, 4, 0, 0, 0, 0, 11, 4, 1, 5, 0, 0, 1, 1, 1, 0, 0, 0]⟩ 18 := by
  change Exec [] W emitCommInvalidStmt ⟨env, hp, [], []⟩
    ⟨env, hp, [], [] ++ [0, 4, 0, 0, 0, 0, 11, 4, 1, 5, 0, 0, 1, 1, 1, 0, 0, 0]⟩ 18
  unfold emitCommInvalidStmt
  repeat (refine exec_wl_cons_c (by omega) ?_)
  exact exec_wl_last_c (by omega)

private theorem emitDemSections_exec {W n k U : ℕ} {dem : Fin k → Fin n → ℤ}
    {demF : List ℕ} {hp : FullHeap} {env : Env} {pref : List ℕ}
    (hW : 2 * k * n + 2 * k + 2 * n + 10 < W) (hUpos : 0 < U) (hUW : U < W)
    (hdem_eq : demF = (List.ofFn fun i : Fin k => (List.ofFn fun v : Fin n => [if dem i v < 0 then 1 else 0, (dem i v).natAbs]).flatten).flatten)
    (hvalsDem : ∀ i v, (dem i v).natAbs < W ∧ (dem i v).natAbs * U < W)
    (hhp2 : hp[2]? = some demF.toArray)
    (hK : env vK = k) (hN : env vN = n) (hU : env vU = U) (hDm : env vDemA = 2) (hI : env vI = 0) :
    let demSecRows := List.ofFn fun i : Fin k =>
      n :: (List.ofFn fun v : Fin n => [2] ++ NetData.signed (dem i v * (U : ℤ))).flatten
    ∃ env' steps,
      Exec [] W (.whileLoop (.bin .less (.var vI) (.var vK))
        (.seq (.writeOut (.var vN))
          (.seq (.setVar vJ (.lit 0))
            (.seq (.whileLoop (.bin .less (.var vJ) (.var vN))
              (.seq (.setVar vPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var vI) (.var vN)) (.var vJ))))
                (.seq (.load vA (.var vDemA) (.var vPos))
                  (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                    (.seq (.load vB (.var vDemA) (.var vPos))
                      (.seq (.writeOut (.lit 2))
                        (.seq (.ifThenElse (.bin .ne (.var vA) (.lit 0))
                            (.seq (.writeOut (.lit 0)) (.writeOut (.bin .mul (.var vB) (.var vU))))
                            (.seq (.writeOut (.bin .mul (.var vB) (.var vU))) (.writeOut (.lit 0))))
                          (.setVar vJ (.bin .add (.var vJ) (.lit 1))))))))))
              (.setVar vI (.bin .add (.var vI) (.lit 1)))))))
        ⟨env, hp, [], pref⟩ ⟨env', hp, [], pref ++ demSecRows.flatten⟩ steps ∧
      steps ≤ k * (10 * n + 5) + 1 ∧
      (∀ z, z ≠ vI → z ≠ vJ → z ≠ vPos → z ≠ vA → z ≠ vB → env' z = env z) := by
  dsimp only
  have h1W : 1 < W := by omega
  let demSecRows := List.ofFn fun i : Fin k =>
    n :: (List.ofFn fun v : Fin n => [2] ++ NetData.signed (dem i v * (U : ℤ))).flatten
  have hLoop : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
      i ≤ k → ev vK = k → ev vN = n → ev vU = U → ev vDemA = 2 → ev vI = i →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.var vI) (.var vK))
          (.seq (.writeOut (.var vN))
            (.seq (.setVar vJ (.lit 0))
              (.seq (.whileLoop (.bin .less (.var vJ) (.var vN))
                (.seq (.setVar vPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var vI) (.var vN)) (.var vJ))))
                  (.seq (.load vA (.var vDemA) (.var vPos))
                    (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                      (.seq (.load vB (.var vDemA) (.var vPos))
                        (.seq (.writeOut (.lit 2))
                          (.seq (.ifThenElse (.bin .ne (.var vA) (.lit 0))
                              (.seq (.writeOut (.lit 0)) (.writeOut (.bin .mul (.var vB) (.var vU))))
                              (.seq (.writeOut (.bin .mul (.var vB) (.var vU))) (.writeOut (.lit 0))))
                            (.setVar vJ (.bin .add (.var vJ) (.lit 1))))))))))
                (.setVar vI (.bin .add (.var vI) (.lit 1)))))))
          ⟨ev, hp, [], out⟩ ⟨ev', hp, [], out ++ (demSecRows.drop i).flatten⟩ steps ∧
        steps ≤ (k - i) * (10 * n + 5) + 1 ∧
        (∀ z, z ≠ vI → z ≠ vJ → z ≠ vPos → z ≠ vA → z ≠ vB → ev' z = ev z) := by
    intro i
    induction hrem : k - i generalizing i with
    | zero =>
      intro ev out hi hKe _ _ _ hIe; have hi' : i = k := by omega
      have hd : demSecRows.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [demSecRows, hi'])
      rw [hd, List.flatten_nil, List.append_nil]
      exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hIe, hKe, hi', show k < W by omega, h1W]),
        by omega, fun _ _ _ _ _ _ => rfl⟩
    | succ d ih =>
      intro ev out hi hKe hNe hUe hDme hIe; have hi_lt : i < k := by omega
      have hc : evalExpr W ev (.bin .less (.var vI) (.var vK)) = some 1 := by
        simp [evalExpr, evalBinOp, hIe, hKe, show i < W by omega, show k < W by omega, h1W, hi_lt]
      have wN : Exec [] W (.writeOut (.var vN)) ⟨ev, hp, [], out⟩ ⟨ev, hp, [], out ++ [n]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, hNe, show n < W by omega])
      have sJ : Exec [] W (.setVar vJ (.lit 0)) ⟨ev, hp, [], out ++ [n]⟩ ⟨ev.set vJ 0, hp, [], out ++ [n]⟩ 1 :=
        .setVar _ (by simp [evalExpr, show 0 < W by omega])
      let vRows := List.ofFn fun v : Fin n => [2] ++ NetData.signed (dem ⟨i, hi_lt⟩ v * (U : ℤ))
      have hInner : ∀ (v : ℕ) (ev0 : Env) (out0 : List ℕ),
          v ≤ n → ev0 vN = n → ev0 vI = i → ev0 vU = U → ev0 vDemA = 2 → ev0 vJ = v →
          ∃ ev' steps,
            Exec [] W (.whileLoop (.bin .less (.var vJ) (.var vN))
              (.seq (.setVar vPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var vI) (.var vN)) (.var vJ))))
                (.seq (.load vA (.var vDemA) (.var vPos))
                  (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                    (.seq (.load vB (.var vDemA) (.var vPos))
                      (.seq (.writeOut (.lit 2))
                        (.seq (.ifThenElse (.bin .ne (.var vA) (.lit 0))
                            (.seq (.writeOut (.lit 0)) (.writeOut (.bin .mul (.var vB) (.var vU))))
                            (.seq (.writeOut (.bin .mul (.var vB) (.var vU))) (.writeOut (.lit 0))))
                          (.setVar vJ (.bin .add (.var vJ) (.lit 1))))))))))
              ⟨ev0, hp, [], out0⟩ ⟨ev', hp, [], out0 ++ (vRows.drop v).flatten⟩ steps ∧
            steps = 10 * (n - v) + 1 ∧
            (∀ z, z ≠ vJ → z ≠ vPos → z ≠ vA → z ≠ vB → ev' z = ev0 z) := by
        intro v
        induction hremV : n - v generalizing v with
        | zero =>
          intro ev0 out0 hv hN0 _ _ _ hJ0; have hv' : v = n := by omega
          have hd : vRows.drop v = [] := List.drop_eq_nil_iff.mpr (by simp [vRows, hv'])
          rw [hd, List.flatten_nil, List.append_nil]
          exact ⟨ev0, 1, .whileFalse (by simp [evalExpr, evalBinOp, hJ0, hN0, hv', show n < W by omega, h1W]),
            by simp, fun _ _ _ _ _ => rfl⟩
        | succ dv ihv =>
          intro ev0 out0 hv hN0 hI0 hU0 hDm0 hJ0; have hv_lt : v < n := by omega
          have hcv : evalExpr W ev0 (.bin .less (.var vJ) (.var vN)) = some 1 := by
            simp [evalExpr, evalBinOp, hJ0, hN0, show v < W by omega, show n < W by omega, h1W, hv_lt]
          have hdmG := demFlat_getElem dem i hi_lt v hv_lt
          dsimp only at hdmG
          let a := if dem ⟨i, hi_lt⟩ ⟨v, hv_lt⟩ < 0 then 1 else 0
          let b := (dem ⟨i, hi_lt⟩ ⟨v, hv_lt⟩).natAbs
          have haW : a < W := by dsimp only [a]; split_ifs <;> omega
          have hbW : b < W := (hvalsDem ⟨i, hi_lt⟩ ⟨v, hv_lt⟩).1
          have hbUW : b * U < W := (hvalsDem ⟨i, hi_lt⟩ ⟨v, hv_lt⟩).2
          have hin_lt : 2 * (i * n + v) + 1 < k * (2 * n) := by nlinarith
          have h2kn_eq : k * (2 * n) = 2 * k * n := by ring
          have hin_W : 2 * (i * n + v) + 1 < W := by omega
          let e1 := ev0.set vPos (2 * (i * n + v)); let e2 := e1.set vA a
          let e3 := e2.set vPos (2 * (i * n + v) + 1); let e4 := e3.set vB b; let e5 := e4.set vJ (v + 1)
          have t1 : Exec [] W (.setVar vPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var vI) (.var vN)) (.var vJ))))
              ⟨ev0, hp, [], out0⟩ ⟨e1, hp, [], out0⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, hI0, hN0, hJ0, show 2 < W by omega, show i < W by omega,
              show n < W by omega, show v < W by omega, show i * n < W by omega, show i * n + v < W by omega,
              show 2 * (i * n + v) < W by omega])
          have t2 : Exec [] W (.load vA (.var vDemA) (.var vPos)) ⟨e1, hp, [], out0⟩ ⟨e2, hp, [], out0⟩ 1 := by
            have h := Exec.load (procs := []) (W := W) (dst := vA) (blkE := .var vDemA) (idxE := .var vPos)
              (b := 2) (idx := 2 * (i * n + v)) (a := demF.toArray) ⟨e1, hp, [], out0⟩
              (by simp [evalExpr, e1, hDm0, show 2 < W by omega]) (by simp [evalExpr, e1, show 2 * (i * n + v) < W by omega])
              hhp2 (by rw [List.size_toArray, hdem_eq, demFlat_length]; omega)
              (by simp only [List.getElem_toArray, hdem_eq, hdmG.2.1]; exact haW)
            simpa [e2, hdem_eq, hdmG.2.1, a] using h
          have t3 : Exec [] W (.setVar vPos (.bin .add (.var vPos) (.lit 1))) ⟨e2, hp, [], out0⟩ ⟨e3, hp, [], out0⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, e2, e1, show 2 * (i * n + v) < W by omega, h1W, show 2 * (i * n + v) + 1 < W by omega])
          have t4 : Exec [] W (.load vB (.var vDemA) (.var vPos)) ⟨e3, hp, [], out0⟩ ⟨e4, hp, [], out0⟩ 1 := by
            have h := Exec.load (procs := []) (W := W) (dst := vB) (blkE := .var vDemA) (idxE := .var vPos)
              (b := 2) (idx := 2 * (i * n + v) + 1) (a := demF.toArray) ⟨e3, hp, [], out0⟩
              (by simp [evalExpr, e3, e2, e1, hDm0, show 2 < W by omega]) (by simp [evalExpr, e3, show 2 * (i * n + v) + 1 < W by omega])
              hhp2 (by rw [List.size_toArray, hdem_eq, demFlat_length]; exact hin_lt)
              (by simp only [List.getElem_toArray, hdem_eq, hdmG.2.2]; exact hbW)
            simpa [e4, hdem_eq, hdmG.2.2, b] using h
          have t5 : Exec [] W (.writeOut (.lit 2)) ⟨e4, hp, [], out0⟩ ⟨e4, hp, [], out0 ++ [2]⟩ 1 :=
            .writeOut _ (by simp [evalExpr, show 2 < W by omega])
          have t6 : Exec [] W (.ifThenElse (.bin .ne (.var vA) (.lit 0))
              (.seq (.writeOut (.lit 0)) (.writeOut (.bin .mul (.var vB) (.var vU))))
              (.seq (.writeOut (.bin .mul (.var vB) (.var vU))) (.writeOut (.lit 0))))
              ⟨e4, hp, [], out0 ++ [2]⟩ ⟨e4, hp, [], out0 ++ [2] ++ NetData.signed (dem ⟨i, hi_lt⟩ ⟨v, hv_lt⟩ * (U : ℤ))⟩ 3 := by
            rw [signed_of_int_mul _ _ hUpos]
            by_cases hneg : dem ⟨i, hi_lt⟩ ⟨v, hv_lt⟩ < 0
            · rw [if_pos hneg]
              have ha1 : a = 1 := if_pos hneg
              have hseq : Exec [] W (.seq (.writeOut (.lit 0)) (.writeOut (.bin .mul (.var vB) (.var vU))))
                  ⟨e4, hp, [], out0 ++ [2]⟩ ⟨e4, hp, [], out0 ++ [2] ++ [0] ++ [b * U]⟩ 2 :=
                .seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
                  (.writeOut _ (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hU0, hbW, hUW, hbUW]))
              have heq : out0 ++ [2] ++ [0] ++ [b * U] = out0 ++ [2] ++ [0, b * U] := by simp [List.append_assoc]
              rw [heq] at hseq
              exact .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, e4, e3, e2, ha1, h1W, show 0 < W by omega]) (by decide) hseq
            · rw [if_neg hneg]
              have ha0 : a = 0 := if_neg hneg
              have hseq : Exec [] W (.seq (.writeOut (.bin .mul (.var vB) (.var vU))) (.writeOut (.lit 0)))
                  ⟨e4, hp, [], out0 ++ [2]⟩ ⟨e4, hp, [], out0 ++ [2] ++ [b * U] ++ [0]⟩ 2 :=
                .seq (.writeOut _ (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hU0, hbW, hUW, hbUW]))
                  (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
              have heq : out0 ++ [2] ++ [b * U] ++ [0] = out0 ++ [2] ++ [b * U, 0] := by simp [List.append_assoc]
              rw [heq] at hseq
              exact .ifFalse (by simp [evalExpr, evalBinOp, e4, e3, e2, ha0, h1W, show 0 < W by omega]) hseq
          have t7 : Exec [] W (.setVar vJ (.bin .add (.var vJ) (.lit 1)))
              ⟨e4, hp, [], out0 ++ [2] ++ NetData.signed (dem ⟨i, hi_lt⟩ ⟨v, hv_lt⟩ * (U : ℤ))⟩
              ⟨e5, hp, [], out0 ++ [2] ++ NetData.signed (dem ⟨i, hi_lt⟩ ⟨v, hv_lt⟩ * (U : ℤ))⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hJ0, show v < W by omega, h1W, show v + 1 < W by omega])
          obtain ⟨ev', k', hrec, hk', hpres'⟩ := ihv (v + 1) (by omega) e5
            (out0 ++ [2] ++ NetData.signed (dem ⟨i, hi_lt⟩ ⟨v, hv_lt⟩ * (U : ℤ))) (by omega)
            (by simp [e5, e4, e3, e2, e1, hN0]) (by simp [e5, e4, e3, e2, e1, hI0])
            (by simp [e5, e4, e3, e2, e1, hU0]) (by simp [e5, e4, e3, e2, e1, hDm0]) (by simp [e5])
          have hout : out0 ++ [2] ++ NetData.signed (dem ⟨i, hi_lt⟩ ⟨v, hv_lt⟩ * (U : ℤ)) ++ (vRows.drop (v + 1)).flatten =
              out0 ++ (vRows.drop v).flatten := by
            have hdr := List.drop_eq_getElem_cons (l := vRows) (i := v) (by simp [vRows]; omega)
            rw [hdr, List.flatten_cons]; simp [vRows, List.append_assoc]
          rw [hout] at hrec
          refine ⟨ev', _, .whileTrue hcv (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 t7)))))) hrec,
            by omega, fun z h1' h2' h3' h4' => by
              rw [hpres' z h1' h2' h3' h4']
              simp [e5, e4, e3, e2, e1, Env.set_ne _ _ h1', Env.set_ne _ _ h2', Env.set_ne _ _ h3', Env.set_ne _ _ h4']⟩
      obtain ⟨ev1, k1, hIn1, hk1', hpres1⟩ := hInner 0 (ev.set vJ 0) (out ++ [n]) (Nat.zero_le _)
        (by simp [hNe]) (by simp [hIe]) (by simp [hUe]) (by simp [hDme]) (by simp)
      simp only [List.drop_zero, Nat.sub_zero] at hIn1 hk1'
      have hev1_I : ev1 vI = i := by rw [hpres1 vI (by decide) (by decide) (by decide) (by decide)]; simp [hIe]
      let ev2 := ev1.set vI (i + 1)
      have sInc : Exec [] W (.setVar vI (.bin .add (.var vI) (.lit 1)))
          ⟨ev1, hp, [], out ++ [n] ++ vRows.flatten⟩ ⟨ev2, hp, [], out ++ [n] ++ vRows.flatten⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hev1_I, show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', kRec, hRec, hkRec, hpresRec⟩ := ih (i + 1) (by omega) ev2 (out ++ [n] ++ vRows.flatten) (by omega)
        (by simp [ev2, hpres1 vK (by decide) (by decide) (by decide) (by decide), hKe])
        (by simp [ev2, hpres1 vN (by decide) (by decide) (by decide) (by decide), hNe])
        (by simp [ev2, hpres1 vU (by decide) (by decide) (by decide) (by decide), hUe])
        (by simp [ev2, hpres1 vDemA (by decide) (by decide) (by decide) (by decide), hDme])
        (by simp [ev2])
      have hout : out ++ [n] ++ vRows.flatten ++ (demSecRows.drop (i + 1)).flatten =
          out ++ (demSecRows.drop i).flatten := by
        have hdr := List.drop_eq_getElem_cons (l := demSecRows) (i := i) (by simp [demSecRows]; omega)
        rw [hdr, List.flatten_cons]; simp [demSecRows, vRows, List.append_assoc]
      rw [hout] at hRec
      refine ⟨ev', _, .whileTrue hc (by decide) (.seq wN (.seq sJ (.seq hIn1 sInc))) hRec, ?_,
        fun z h1' h2' h3' h4' h5' => by
          rw [hpresRec z h1' h2' h3' h4' h5']; simp only [ev2, Env.set_ne _ _ h1']
          rw [hpres1 z h2' h3' h4' h5']; simp [Env.set_ne _ _ h2']⟩
      have hmul : (d + 1) * (10 * n + 5) = d * (10 * n + 5) + (10 * n + 5) := by ring
      clear * - hmul hk1' hkRec; omega
  obtain ⟨ev', k', hex, hk', hpres⟩ := hLoop 0 env pref (Nat.zero_le _) hK hN hU hDm hI
  simp only [List.drop_zero, Nat.sub_zero] at hex hk'
  exact ⟨ev', k', hex, hk', hpres⟩

private theorem emitStartSections_exec {W m k U : ℕ} {startF : Fin k → Fin m → ℕ}
    {stF : List ℕ} {hp : FullHeap} {env : Env} {pref : List ℕ}
    (hW : k * m + 2 * k + 2 * m + 10 < W) (hUW : U < W)
    (hst_eq : stF = (List.ofFn fun i : Fin k => List.ofFn (startF i)).flatten)
    (hvalsSt : ∀ i e, startF i e < W ∧ startF i e * U < W)
    (hhp3 : hp[3]? = some stF.toArray)
    (hK : env vK = k) (hM : env vM = m) (hU : env vU = U) (hSt : env vStA = 3) (hI : env vI = 0) :
    let stSecRows := List.ofFn fun i : Fin k =>
      m :: (List.ofFn fun e : Fin m => [2, startF i e * U, 0]).flatten
    ∃ env' steps,
      Exec [] W (.whileLoop (.bin .less (.var vI) (.var vK))
        (.seq (.writeOut (.var vM))
          (.seq (.setVar vJ (.lit 0))
            (.seq (.whileLoop (.bin .less (.var vJ) (.var vM))
              (.seq (.setVar vPos (.bin .add (.bin .mul (.var vI) (.var vM)) (.var vJ)))
                (.seq (.load vC (.var vStA) (.var vPos))
                  (.seq (.writeOut (.lit 2))
                    (.seq (.writeOut (.bin .mul (.var vC) (.var vU)))
                      (.seq (.writeOut (.lit 0))
                        (.setVar vJ (.bin .add (.var vJ) (.lit 1)))))))))
              (.setVar vI (.bin .add (.var vI) (.lit 1)))))))
        ⟨env, hp, [], pref⟩ ⟨env', hp, [], pref ++ stSecRows.flatten⟩ steps ∧
      steps ≤ k * (7 * m + 5) + 1 := by
  dsimp only
  have h1W : 1 < W := by omega
  let stSecRows := List.ofFn fun i : Fin k =>
    m :: (List.ofFn fun e : Fin m => [2, startF i e * U, 0]).flatten
  have hLoop : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
      i ≤ k → ev vK = k → ev vM = m → ev vU = U → ev vStA = 3 → ev vI = i →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.var vI) (.var vK))
          (.seq (.writeOut (.var vM))
            (.seq (.setVar vJ (.lit 0))
              (.seq (.whileLoop (.bin .less (.var vJ) (.var vM))
                (.seq (.setVar vPos (.bin .add (.bin .mul (.var vI) (.var vM)) (.var vJ)))
                  (.seq (.load vC (.var vStA) (.var vPos))
                    (.seq (.writeOut (.lit 2))
                      (.seq (.writeOut (.bin .mul (.var vC) (.var vU)))
                        (.seq (.writeOut (.lit 0))
                          (.setVar vJ (.bin .add (.var vJ) (.lit 1)))))))))
                (.setVar vI (.bin .add (.var vI) (.lit 1)))))))
          ⟨ev, hp, [], out⟩ ⟨ev', hp, [], out ++ (stSecRows.drop i).flatten⟩ steps ∧
        steps ≤ (k - i) * (7 * m + 5) + 1 := by
    intro i
    induction hrem : k - i generalizing i with
    | zero =>
      intro ev out hi hKe _ _ _ hIe; have hi' : i = k := by omega
      have hd : stSecRows.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [stSecRows, hi'])
      rw [hd, List.flatten_nil, List.append_nil]
      exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hIe, hKe, hi', show k < W by omega, h1W]), by omega⟩
    | succ d ih =>
      intro ev out hi hKe hMe hUe hSt0 hIe; have hi_lt : i < k := by omega
      have hc : evalExpr W ev (.bin .less (.var vI) (.var vK)) = some 1 := by
        simp [evalExpr, evalBinOp, hIe, hKe, show i < W by omega, show k < W by omega, h1W, hi_lt]
      have wM : Exec [] W (.writeOut (.var vM)) ⟨ev, hp, [], out⟩ ⟨ev, hp, [], out ++ [m]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, hMe, show m < W by omega])
      have sJ : Exec [] W (.setVar vJ (.lit 0)) ⟨ev, hp, [], out ++ [m]⟩ ⟨ev.set vJ 0, hp, [], out ++ [m]⟩ 1 :=
        .setVar _ (by simp [evalExpr, show 0 < W by omega])
      let eRows := List.ofFn fun e : Fin m => [2, startF ⟨i, hi_lt⟩ e * U, 0]
      have hInner : ∀ (e : ℕ) (ev0 : Env) (out0 : List ℕ),
          e ≤ m → ev0 vM = m → ev0 vI = i → ev0 vU = U → ev0 vStA = 3 → ev0 vJ = e →
          ∃ ev' steps,
            Exec [] W (.whileLoop (.bin .less (.var vJ) (.var vM))
              (.seq (.setVar vPos (.bin .add (.bin .mul (.var vI) (.var vM)) (.var vJ)))
                (.seq (.load vC (.var vStA) (.var vPos))
                  (.seq (.writeOut (.lit 2))
                    (.seq (.writeOut (.bin .mul (.var vC) (.var vU)))
                      (.seq (.writeOut (.lit 0))
                        (.setVar vJ (.bin .add (.var vJ) (.lit 1)))))))))
              ⟨ev0, hp, [], out0⟩ ⟨ev', hp, [], out0 ++ (eRows.drop e).flatten⟩ steps ∧
            steps = 7 * (m - e) + 1 ∧ (∀ z, z ≠ vJ → z ≠ vPos → z ≠ vC → ev' z = ev0 z) := by
        intro e
        induction hremE : m - e generalizing e with
        | zero =>
          intro ev0 out0 he hM0 _ _ _ hJ0; have he' : e = m := by omega
          have hd : eRows.drop e = [] := List.drop_eq_nil_iff.mpr (by simp [eRows, he'])
          rw [hd, List.flatten_nil, List.append_nil]
          exact ⟨ev0, 1, .whileFalse (by simp [evalExpr, evalBinOp, hJ0, hM0, he', show m < W by omega, h1W]),
            by simp, fun _ _ _ _ => rfl⟩
        | succ de ihe =>
          intro ev0 out0 he hM0 hI0 hU0 hSt1 hJ0; have he_lt : e < m := by omega
          have hce : evalExpr W ev0 (.bin .less (.var vJ) (.var vM)) = some 1 := by
            simp [evalExpr, evalBinOp, hJ0, hM0, show e < W by omega, show m < W by omega, h1W, he_lt]
          have hstG := startFlat_getElem startF i hi_lt e he_lt
          dsimp only at hstG
          let c := startF ⟨i, hi_lt⟩ ⟨e, he_lt⟩
          have hcW : c < W := (hvalsSt ⟨i, hi_lt⟩ ⟨e, he_lt⟩).1
          have hcUW : c * U < W := (hvalsSt ⟨i, hi_lt⟩ ⟨e, he_lt⟩).2
          have him_lt : i * m + e < k * m := by nlinarith
          have him_le : i * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
          let e1 := ev0.set vPos (i * m + e); let e2 := e1.set vC c; let e3 := e2.set vJ (e + 1)
          have t1 : Exec [] W (.setVar vPos (.bin .add (.bin .mul (.var vI) (.var vM)) (.var vJ)))
              ⟨ev0, hp, [], out0⟩ ⟨e1, hp, [], out0⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, hI0, hM0, hJ0, show i < W by omega, show m < W by omega,
              show e < W by omega, show i * m < W by omega, show i * m + e < W by omega])
          have t2 : Exec [] W (.load vC (.var vStA) (.var vPos)) ⟨e1, hp, [], out0⟩ ⟨e2, hp, [], out0⟩ 1 := by
            have h := Exec.load (procs := []) (W := W) (dst := vC) (blkE := .var vStA) (idxE := .var vPos)
              (b := 3) (idx := i * m + e) (a := stF.toArray) ⟨e1, hp, [], out0⟩
              (by simp [evalExpr, e1, hSt1, show 3 < W by omega]) (by simp [evalExpr, e1, show i * m + e < W by omega])
              hhp3 (by rw [List.size_toArray, hst_eq, startFlat_length]; exact him_lt)
              (by simp only [List.getElem_toArray, hst_eq, hstG.2]; exact hcW)
            simpa [e2, hst_eq, hstG.2, c] using h
          have t3 : Exec [] W (.writeOut (.lit 2)) ⟨e2, hp, [], out0⟩ ⟨e2, hp, [], out0 ++ [2]⟩ 1 :=
            .writeOut _ (by simp [evalExpr, show 2 < W by omega])
          have t4 : Exec [] W (.writeOut (.bin .mul (.var vC) (.var vU))) ⟨e2, hp, [], out0 ++ [2]⟩
              ⟨e2, hp, [], out0 ++ [2] ++ [c * U]⟩ 1 :=
            .writeOut _ (by simp [evalExpr, evalBinOp, e2, e1, hU0, hcW, hUW, hcUW])
          have t5 : Exec [] W (.writeOut (.lit 0)) ⟨e2, hp, [], out0 ++ [2] ++ [c * U]⟩
              ⟨e2, hp, [], out0 ++ [2] ++ [c * U] ++ [0]⟩ 1 :=
            .writeOut _ (by simp [evalExpr, show 0 < W by omega])
          have t6 : Exec [] W (.setVar vJ (.bin .add (.var vJ) (.lit 1)))
              ⟨e2, hp, [], out0 ++ [2] ++ [c * U] ++ [0]⟩ ⟨e3, hp, [], out0 ++ [2] ++ [c * U] ++ [0]⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, e2, e1, hJ0, show e < W by omega, h1W, show e + 1 < W by omega])
          obtain ⟨ev', k', hrec, hk', hpres'⟩ := ihe (e + 1) (by omega) e3 (out0 ++ [2] ++ [c * U] ++ [0]) (by omega)
            (by simp [e3, e2, e1, hM0]) (by simp [e3, e2, e1, hI0]) (by simp [e3, e2, e1, hU0])
            (by simp [e3, e2, e1, hSt1]) (by simp [e3])
          have hout : out0 ++ [2] ++ [c * U] ++ [0] ++ (eRows.drop (e + 1)).flatten = out0 ++ (eRows.drop e).flatten := by
            have hdr := List.drop_eq_getElem_cons (l := eRows) (i := e) (by simp [eRows]; omega)
            rw [hdr, List.flatten_cons]; simp [eRows, c, List.append_assoc]
          rw [hout] at hrec
          refine ⟨ev', _, .whileTrue hce (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 t6))))) hrec,
            by omega, fun z h1' h2' h3' => by
              rw [hpres' z h1' h2' h3']; simp [e3, e2, e1, Env.set_ne _ _ h1', Env.set_ne _ _ h2', Env.set_ne _ _ h3']⟩
      obtain ⟨ev1, k1, hIn1, hk1', hpres1⟩ := hInner 0 (ev.set vJ 0) (out ++ [m]) (Nat.zero_le _)
        (by simp [hMe]) (by simp [hIe]) (by simp [hUe]) (by simp [hSt0]) (by simp)
      simp only [List.drop_zero, Nat.sub_zero] at hIn1 hk1'
      have hev1_I : ev1 vI = i := by rw [hpres1 vI (by decide) (by decide) (by decide)]; simp [hIe]
      let ev2 := ev1.set vI (i + 1)
      have sInc : Exec [] W (.setVar vI (.bin .add (.var vI) (.lit 1)))
          ⟨ev1, hp, [], out ++ [m] ++ eRows.flatten⟩ ⟨ev2, hp, [], out ++ [m] ++ eRows.flatten⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hev1_I, show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', kRec, hRec, hkRec⟩ := ih (i + 1) (by omega) ev2 (out ++ [m] ++ eRows.flatten) (by omega)
        (by simp [ev2, hpres1 vK (by decide) (by decide) (by decide), hKe])
        (by simp [ev2, hpres1 vM (by decide) (by decide) (by decide), hMe])
        (by simp [ev2, hpres1 vU (by decide) (by decide) (by decide), hUe])
        (by simp [ev2, hpres1 vStA (by decide) (by decide) (by decide), hSt0]) (by simp [ev2])
      have hout : out ++ [m] ++ eRows.flatten ++ (stSecRows.drop (i + 1)).flatten = out ++ (stSecRows.drop i).flatten := by
        have hdr := List.drop_eq_getElem_cons (l := stSecRows) (i := i) (by simp [stSecRows]; omega)
        rw [hdr, List.flatten_cons]; simp [stSecRows, eRows, List.append_assoc]
      rw [hout] at hRec
      refine ⟨ev', _, .whileTrue hc (by decide) (.seq wM (.seq sJ (.seq hIn1 sInc))) hRec, ?_⟩
      have hmul : (d + 1) * (7 * m + 5) = d * (7 * m + 5) + (7 * m + 5) := by ring
      clear * - hmul hk1' hkRec; omega
  obtain ⟨ev', k', hex, hk'⟩ := hLoop 0 env pref (Nat.zero_le _) hK hM hU hSt hI
  simp only [List.drop_zero, Nat.sub_zero] at hex hk'
  exact ⟨ev', k', hex, hk'⟩

private theorem clog_le_logInput_comm (x : CommInput) {a : ℕ}
    (ha : a ≤ 64 * (inputMetric x + 2) ^ 2) :
    Nat.clog 2 a ≤ 2 * TDMachine.logInputSize x + 10 := by
  change Nat.clog 2 a ≤ 2 * (Nat.log 2 (inputMetric x) + 1) + 10
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (inputMetric x)
  have h2 : (inputMetric x + 2) ^ 2 ≤ (2 * 2 ^ (Nat.log 2 (inputMetric x) + 1)) ^ 2 :=
    Nat.pow_le_pow_left (by have := Nat.pow_pos (a := 2) (n := Nat.log 2 (inputMetric x) + 1) (by decide); omega) 2
  have hpow : 64 * (inputMetric x + 2) ^ 2 ≤ 2 ^ (2 * (Nat.log 2 (inputMetric x) + 1) + 10) := by
    calc 64 * (inputMetric x + 2) ^ 2
        ≤ 64 * (2 * 2 ^ (Nat.log 2 (inputMetric x) + 1)) ^ 2 := Nat.mul_le_mul_left 64 h2
      _ = 256 * (2 ^ (Nat.log 2 (inputMetric x) + 1)) ^ 2 := by ring
      _ ≤ 1024 * (2 ^ (Nat.log 2 (inputMetric x) + 1)) ^ 2 := by omega
      _ = 2 ^ 10 * 2 ^ (2 * (Nat.log 2 (inputMetric x) + 1)) := by
          rw [← pow_mul, Nat.mul_comm _ 2]; norm_num
      _ = 2 ^ (2 * (Nat.log 2 (inputMetric x) + 1) + 10) := by
          rw [← pow_add, Nat.add_comm]
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (ha.trans hpow)

set_option maxHeartbeats 4800000 in
-- Multi-stage pre-codec execution proof for general-demand k-commodity flow.
theorem preCommProg_exec (bits : Budget) (x : CommInput) :
    ∃ st steps,
      Exec (preCommProg bits).procs (WPreComm bits x) (preCommProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st steps ∧
      steps ≤ (120 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if commBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (commBitsOf bits x, (commMetaOf x, commInnerInOf x)) := by
  classical
  rcases x with ⟨n, m, k, G, cap, dem, start, eps⟩
  set x : CommInput := ⟨n, m, k, G, cap, dem, start, eps⟩
  set W := WPreComm bits x
  have hW_def : W = commBitsOf bits x + 65536 * (inputMetric x + 2) ^ 6 +
      4 * (logScale (commInputOf x)) ^ bits.degree + 4 * bits.factor + 64 := rfl
  have h1W : 1 < W := by omega
  have hmet_len : (Code.encode (Value := ℕ) x).length ≤ inputMetric x := length_le_inputMetric x
  have hval_le : ∀ v ∈ Code.encode (Value := ℕ) x, v ≤ inputMetric x := fun v hv => le_inputMetric x hv
  have hpow6 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 6 := by
    have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 6 by decide)
    simpa only [pow_one] using this
  let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
  let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
  let eCard := G.edgeSet.toFinite.toFinset.card
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
  let demRows := List.ofFn fun i : Fin k => (List.ofFn fun v : Fin n => [if dem i v < 0 then 1 else 0, (dem i v).natAbs]).flatten
  let demBlocks := (List.ofFn fun i : Fin k => n :: (List.ofFn fun v : Fin n => [if dem i v < 0 then 1 else 0, (dem i v).natAbs]).flatten).flatten
  let startRows := List.ofFn fun i : Fin k => (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map (start i)
  let startBlocks := (List.ofFn fun i : Fin k => eCard :: (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map (start i)).flatten
  let epsSgn : ℕ := if eps.num < 0 then 1 else 0
  let epsNum : ℕ := eps.num.natAbs
  let epsDen : ℕ := eps.den
  have hcode : Code.encode (Value := ℕ) x =
      [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: demBlocks) ++ (k :: startBlocks) ++
      [epsSgn, epsNum, epsDen] :=
    code_commInput x
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = eCard := by
    rw [Finset.length_sort]; dsimp only [eCard]
    refine Finset.card_bij (fun e _ => e.1) (fun e _ => (Set.Finite.mem_toFinset _).mpr e.2)
      (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Set.Finite.mem_toFinset _).mp he⟩, by simp, rfl⟩)
  have hepLen : epFlat.length = 2 * eCard := by
    dsimp only [epFlat]; rw [List.length_flatten, List.map_map]
    have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
        (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) = List.replicate eCard 2 := by
      apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hcardSub]); intro i _ _; simp
    rw [hc, List.sum_replicate, smul_eq_mul]; omega
  have hcapLen : capList.length = eCard := by dsimp only [capList]; rw [List.length_map, hcardSub]
  have hdemEach : ∀ r ∈ demRows, r.length = 2 * n := by
    intro r hr; simp only [demRows, List.mem_ofFn] at hr; obtain ⟨i, rfl⟩ := hr
    exact demRow_length (dem i)
  have hstEach : ∀ r ∈ startRows, r.length = eCard := by
    intro r hr; simp only [startRows, List.mem_ofFn] at hr; obtain ⟨i, rfl⟩ := hr
    rw [List.length_map, hcardSub]
  have hdemZip : demBlocks = (List.zipWith List.cons (List.replicate k n) demRows).flatten := by
    dsimp only [demBlocks, demRows]; congr 1
    apply List.ext_getElem (by simp) (fun i hi _ => by simp)
  have hstZip : startBlocks = (List.zipWith List.cons (List.replicate k eCard) startRows).flatten := by
    dsimp only [startBlocks, startRows]; congr 1
    apply List.ext_getElem (by simp) (fun i hi _ => by simp)
  have hdemBLen : demBlocks.length = k * (1 + 2 * n) := by
    rw [hdemZip, List.length_flatten]
    have hm : (List.zipWith List.cons (List.replicate k n) demRows).map List.length = List.replicate k (1 + 2 * n) := by
      apply List.ext_getElem (by simp [demRows])
      intro i hi _; simp only [List.getElem_map, List.getElem_zipWith, List.getElem_replicate, List.length_cons]
      have := hdemEach _ (List.getElem_mem (l := demRows) (by simp [demRows] at hi ⊢; omega))
      omega
    rw [hm, List.sum_replicate, smul_eq_mul]
  have hstBLen : startBlocks.length = k * (1 + eCard) := by
    rw [hstZip, List.length_flatten]
    have hm : (List.zipWith List.cons (List.replicate k eCard) startRows).map List.length = List.replicate k (1 + eCard) := by
      apply List.ext_getElem (by simp [startRows])
      intro i hi _; simp only [List.getElem_map, List.getElem_zipWith, List.getElem_replicate, List.length_cons]
      have := hstEach _ (List.getElem_mem (l := startRows) (by simp [startRows] at hi ⊢; omega))
      omega
    rw [hm, List.sum_replicate, smul_eq_mul]
  have hlen_x : (Code.encode (Value := ℕ) x).length =
      vList.length + eList.length + 3 * eCard + k * (1 + 2 * n) + k * (1 + eCard) + 12 := by
    rw [hcode]; simp [hepLen, hcapLen, hdemBLen, hstBLen]; omega
  have hmem : ∀ w, w ∈ [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: demBlocks) ++ (k :: startBlocks) ++
      [epsSgn, epsNum, epsDen] →
      w ≤ inputMetric x := fun w hw => hval_le w (hcode ▸ hw)
  have hn_le := hmem n (by simp); have hm_le := hmem m (by simp); have hk_le := hmem k (by simp)
  have hES_le := hmem epsSgn (by simp); have hEN_le := hmem epsNum (by simp); have hED_le := hmem epsDen (by simp)
  have hdemVal : ∀ r ∈ demRows, ∀ v ∈ r, v ≤ inputMetric x := by
    intro r hr v hv; apply hmem v; simp only [List.mem_append, List.mem_cons]
    left; left; right; right; rw [hdemZip]; exact List.mem_flatten.mpr (by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      refine ⟨n :: demRows[i], ?_, List.mem_cons_of_mem _ hv⟩
      exact List.mem_iff_getElem.mpr ⟨i, by simp [demRows] at hi ⊢; omega, by simp⟩)
  have hstVal : ∀ r ∈ startRows, ∀ v ∈ r, v ≤ inputMetric x := by
    intro r hr v hv; apply hmem v; simp only [List.mem_append, List.mem_cons]
    left; right; right; rw [hstZip]; exact List.mem_flatten.mpr (by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      refine ⟨eCard :: startRows[i], ?_, List.mem_cons_of_mem _ hv⟩
      exact List.mem_iff_getElem.mpr ⟨i, by simp [startRows] at hi ⊢; omega, by simp⟩)
  -- Step 1: parse stream into 4 heap arrays `hp4`
  let hp4 : FullHeap := [epFlat.toArray, capList.toArray, demRows.flatten.toArray, startRows.flatten.toArray]
  have hparse : ∃ envP kP,
      Exec [] W parseCommStmt ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ ⟨envP, hp4, [], []⟩ kP ∧
      kP ≤ 7 * (Code.encode (Value := ℕ) x).length + 45 ∧
      envP vN = n ∧ envP vM = m ∧ envP vK = k ∧ envP vVCnt = vList.length ∧ envP vECnt = eList.length ∧
      envP vEpA = 0 ∧ envP vCapA = 1 ∧ envP vDemA = 2 ∧ envP vStA = 3 ∧
      envP vEpsSgn = epsSgn ∧ envP vEpsNum = epsNum ∧ envP vEpsDen = epsDen := by
    let r1 := m :: k :: (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: demBlocks) ++ (k :: startBlocks) ++ [epsSgn, epsNum, epsDen]
    let r2 := k :: (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: demBlocks) ++ (k :: startBlocks) ++ [epsSgn, epsNum, epsDen]
    let r3 := (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: demBlocks) ++ (k :: startBlocks) ++ [epsSgn, epsNum, epsDen]
    let r4 := vList ++ ((eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: demBlocks) ++ (k :: startBlocks) ++ [epsSgn, epsNum, epsDen])
    let r5 := (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: demBlocks) ++ (k :: startBlocks) ++ [epsSgn, epsNum, epsDen]
    let r6 := eList ++ ((eCard :: epFlat) ++ (eCard :: capList) ++ (k :: demBlocks) ++ (k :: startBlocks) ++ [epsSgn, epsNum, epsDen])
    let r7 := (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: demBlocks) ++ (k :: startBlocks) ++ [epsSgn, epsNum, epsDen]
    let r8 := epFlat ++ ((eCard :: capList) ++ (k :: demBlocks) ++ (k :: startBlocks) ++ [epsSgn, epsNum, epsDen])
    let r9 := (eCard :: capList) ++ (k :: demBlocks) ++ (k :: startBlocks) ++ [epsSgn, epsNum, epsDen]
    let r10 := capList ++ ((k :: demBlocks) ++ (k :: startBlocks) ++ [epsSgn, epsNum, epsDen])
    let r11 := (k :: demBlocks) ++ (k :: startBlocks) ++ [epsSgn, epsNum, epsDen]
    let r12 := demBlocks ++ ((k :: startBlocks) ++ [epsSgn, epsNum, epsDen])
    let r13 := (k :: startBlocks) ++ [epsSgn, epsNum, epsDen]
    let r14 := startBlocks ++ [epsSgn, epsNum, epsDen]
    let p1 := Env.empty.set vN n; let p2 := p1.set vM m; let p3 := p2.set vK k; let p4 := p3.set vVCnt vList.length
    have a1 : Exec [] W (.readIn vN) ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ ⟨p1, [], r1, []⟩ 1 :=
      .readIn _ (by rw [hcode]; simp [r1]) (by omega)
    have a2 : Exec [] W (.readIn vM) ⟨p1, [], r1, []⟩ ⟨p2, [], r2, []⟩ 1 := .readIn _ rfl (by omega)
    have a3 : Exec [] W (.readIn vK) ⟨p2, [], r2, []⟩ ⟨p3, [], r3, []⟩ 1 := .readIn _ rfl (by omega)
    have a4 : Exec [] W (.readIn vVCnt) ⟨p3, [], r3, []⟩ ⟨p4, [], r4, []⟩ 1 := .readIn _ (by simp [r3, r4]) (by omega)
    obtain ⟨p5, k5, a5, hk5, hp5⟩ := skipN_exec (procs := []) (W := W) (cntV := vVCnt) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (xs := vList) (rest := r5) (st := ⟨p4, [], r4, []⟩) h1W (by simp [p4])
      (by omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
    let p6 := p5.set vECnt eList.length
    have a6 : Exec [] W (.readIn vECnt) ⟨p5, [], r5, []⟩ ⟨p6, [], r6, []⟩ 1 := .readIn _ (by simp [r5, r6]) (by omega)
    obtain ⟨p7, k7, a7, hk7, hp7⟩ := skipN_exec (procs := []) (W := W) (cntV := vECnt) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (xs := eList) (rest := r7) (st := ⟨p6, [], r6, []⟩) h1W (by simp [p6])
      (by omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
    let p8 := p7.set vECard eCard; let p9 := p8.set vLen2 (eCard + eCard)
    have a8 : Exec [] W (.readIn vECard) ⟨p7, [], r7, []⟩ ⟨p8, [], r8, []⟩ 1 := .readIn _ (by simp [r7, r8]) (by omega)
    have a9 : Exec [] W (.setVar vLen2 (.bin .add (.var vECard) (.var vECard))) ⟨p8, [], r8, []⟩ ⟨p9, [], r8, []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, p8, show eCard < W by omega, show eCard + eCard < W by omega])
    obtain ⟨p10, k10, a10, hk10, hEp10, hp10⟩ := readArray_exec (procs := []) (W := W)
      (arrV := vEpA) (lenV := vLen2) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (xs := epFlat) (rest := r9) (st := ⟨p9, [], r8, []⟩) h1W (by simp [p9, hepLen]; omega)
      (by omega) (by simp; omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
    let p11 := p10.set vLen eCard
    have a11 : Exec [] W (.readIn vLen) ⟨p10, [epFlat.toArray], r9, []⟩ ⟨p11, [epFlat.toArray], r10, []⟩ 1 :=
      .readIn _ (by simp [r9, r10]) (by omega)
    obtain ⟨p12, k12, a12, hk12, hCap12, hp12⟩ := readArray_exec (procs := []) (W := W)
      (arrV := vCapA) (lenV := vLen) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (xs := capList) (rest := r11) (st := ⟨p11, [epFlat.toArray], r10, []⟩) h1W (by simp [p11, hcapLen])
      (by omega) (by simp; omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
    have hp12_N : p12 vN = n := by
      rw [hp12 _ (by decide) (by decide) (by decide)]; simp only [p11, Env.set_ne _ _ (by decide : vN ≠ vLen)]
      rw [hp10 _ (by decide) (by decide) (by decide)]; simp only [p9, p8, Env.set_ne _ _ (by decide : vN ≠ vLen2), Env.set_ne _ _ (by decide : vN ≠ vECard)]
      rw [hp7 _ (by decide) (by decide)]; simp only [p6, Env.set_ne _ _ (by decide : vN ≠ vECnt)]
      rw [hp5 _ (by decide) (by decide)]; simp [p4, p3, p2, p1]
    have hp12_EC : p12 vECard = eCard := by
      rw [hp12 _ (by decide) (by decide) (by decide)]; simp only [p11, Env.set_ne _ _ (by decide : vECard ≠ vLen)]
      rw [hp10 _ (by decide) (by decide) (by decide)]; simp [p9, p8]
    let p13 := p12.set vLen k; let p14 := p13.set vRowLen (n + n)
    have a13 : Exec [] W (.readIn vLen) ⟨p12, [epFlat.toArray, capList.toArray], r11, []⟩
        ⟨p13, [epFlat.toArray, capList.toArray], r12, []⟩ 1 := .readIn _ (by simp [r11, r12]) (by omega)
    have a14 : Exec [] W (.setVar vRowLen (.bin .add (.var vN) (.var vN)))
        ⟨p13, [epFlat.toArray, capList.toArray], r12, []⟩
        ⟨p14, [epFlat.toArray, capList.toArray], r12, []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, p13, hp12_N, show n < W by omega, show n + n < W by omega])
    have hk2nW : k * (2 * n) + 1 < W := by
      have : k * (1 + 2 * n) ≤ inputMetric x := by omega
      have : k * (2 * n) ≤ k * (1 + 2 * n) := Nat.mul_le_mul_left k (by omega)
      omega
    obtain ⟨p15, k15, a15, hk15, hDem15, hp15⟩ := readFlatBlocks_exec (procs := []) (W := W)
      (arrV := vDemA) (cntV := vLen) (rowLenV := vRowLen) (curV := vPos) (iV := vI) (jV := vJ) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (cnt := k) (rowLen := 2 * n) (tags := List.replicate k n) (rows := demRows)
      (rest := r13) (st := ⟨p14, [epFlat.toArray, capList.toArray], r12, []⟩)
      h1W (by simp [p14, Env.set_ne _ _ (by decide : vLen ≠ vRowLen), p13]) (by simp [p14]; omega) (by omega) (by omega) hk2nW (by simp; omega)
      (by simp) (by simp [demRows]) hdemEach (by dsimp only [r12, r13]; rw [hdemZip])
      (fun t ht => by simp at ht; omega) (fun r hr v hv => by have := hdemVal r hr v hv; omega)
    let p16 := p15.set vLen k
    have a16 : Exec [] W (.readIn vLen) ⟨p15, [epFlat.toArray, capList.toArray, demRows.flatten.toArray], r13, []⟩
        ⟨p16, [epFlat.toArray, capList.toArray, demRows.flatten.toArray], r14, []⟩ 1 :=
      .readIn _ (by simp [r13, r14]) (by omega)
    have hkeCW : k * eCard + 1 < W := by
      have : k * (1 + eCard) ≤ inputMetric x := by omega
      have : k * eCard ≤ k * (1 + eCard) := Nat.mul_le_mul_left k (by omega)
      omega
    obtain ⟨p17, k17, a17, hk17, hSt17, hp17⟩ := readFlatBlocks_exec (procs := []) (W := W)
      (arrV := vStA) (cntV := vLen) (rowLenV := vECard) (curV := vPos) (iV := vI) (jV := vJ) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (cnt := k) (rowLen := eCard) (tags := List.replicate k eCard) (rows := startRows)
      (rest := [epsSgn, epsNum, epsDen]) (st := ⟨p16, [epFlat.toArray, capList.toArray, demRows.flatten.toArray], r14, []⟩)
      h1W (by simp [p16])
      (by simp only [p16, Env.set_ne _ _ (by decide : vECard ≠ vLen)]
          rw [hp15 vECard (by decide) (by decide) (by decide) (by decide) (by decide)]
          simp [p14, p13, hp12_EC])
      (by omega) (by omega) hkeCW (by simp; omega)
      (by simp) (by simp [startRows]) hstEach (by simp [r14, hstZip])
      (fun t ht => by simp at ht; omega) (fun r hr v hv => by have := hstVal r hr v hv; omega)
    let p18 := p17.set vEpsSgn epsSgn; let p19 := p18.set vEpsNum epsNum; let p20 := p19.set vEpsDen epsDen
    have a18 : Exec [] W (.readIn vEpsSgn) ⟨p17, hp4, [epsSgn, epsNum, epsDen], []⟩ ⟨p18, hp4, [epsNum, epsDen], []⟩ 1 :=
      .readIn _ rfl (by omega)
    have a19 : Exec [] W (.readIn vEpsNum) ⟨p18, hp4, [epsNum, epsDen], []⟩ ⟨p19, hp4, [epsDen], []⟩ 1 :=
      .readIn _ rfl (by omega)
    have a20 : Exec [] W (.readIn vEpsDen) ⟨p19, hp4, [epsDen], []⟩ ⟨p20, hp4, [], []⟩ 1 :=
      .readIn _ rfl (by omega)
    have hmul1 : k + k * (2 * n) = k * (1 + 2 * n) := by ring
    have hmul2 : k + k * eCard = k * (1 + eCard) := by ring
    have hpre17 : ∀ z, z ≠ vLen → z ≠ vLen2 → z ≠ vECard → z ≠ vRowLen → z ≠ vEpA → z ≠ vCapA →
        z ≠ vDemA → z ≠ vStA → z ≠ vPos → z ≠ vI → z ≠ vJ → z ≠ vIdx → z ≠ vTmp →
        z ≠ vECnt → z ≠ vEpsSgn → z ≠ vEpsNum → z ≠ vEpsDen → p20 z = p4 z :=
      fun z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 => by
        simp only [p20, p19, p18, Env.set_ne _ _ h17, Env.set_ne _ _ h16, Env.set_ne _ _ h15]
        rw [hp17 z h8 h9 h10 h11 h13]; simp only [p16, Env.set_ne _ _ h1]
        rw [hp15 z h7 h9 h10 h11 h13]; simp only [p14, p13, Env.set_ne _ _ h4, Env.set_ne _ _ h1]
        rw [hp12 z h6 h12 h13]; simp only [p11, Env.set_ne _ _ h1]
        rw [hp10 z h5 h12 h13]; simp only [p9, p8, Env.set_ne _ _ h2, Env.set_ne _ _ h3]
        rw [hp7 z h12 h13]; simp only [p6, Env.set_ne _ _ h14]; exact hp5 z h12 h13
    refine ⟨p20, _, .seq a1 (.seq a2 (.seq a3 (.seq a4 (.seq a5 (.seq a6 (.seq a7 (.seq a8
      (.seq a9 (.seq a10 (.seq a11 (.seq a12 (.seq a13 (.seq a14 (.seq a15 (.seq a16
        (.seq a17 (.seq a18 (.seq a19 a20)))))))))))))))))),
      by omega,
      by rw [hpre17 vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [p4, p3, p2, p1],
      by rw [hpre17 vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [p4, p3, p2],
      by rw [hpre17 vK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [p4, p3],
      by rw [hpre17 vVCnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [p4],
      by simp only [p20, p19, p18, Env.set_ne _ _ (by decide : vECnt ≠ vEpsDen), Env.set_ne _ _ (by decide : vECnt ≠ vEpsNum), Env.set_ne _ _ (by decide : vECnt ≠ vEpsSgn)]
         rw [hp17 vECnt (by decide) (by decide) (by decide) (by decide) (by decide)]
         simp only [p16, Env.set_ne _ _ (by decide : vECnt ≠ vLen)]
         rw [hp15 vECnt (by decide) (by decide) (by decide) (by decide) (by decide)]
         simp only [p14, p13, Env.set_ne _ _ (by decide : vECnt ≠ vRowLen), Env.set_ne _ _ (by decide : vECnt ≠ vLen)]
         rw [hp12 vECnt (by decide) (by decide) (by decide)]
         simp only [p11, Env.set_ne _ _ (by decide : vECnt ≠ vLen)]
         rw [hp10 vECnt (by decide) (by decide) (by decide)]
         simp only [p9, p8, Env.set_ne _ _ (by decide : vECnt ≠ vLen2), Env.set_ne _ _ (by decide : vECnt ≠ vECard)]
         rw [hp7 vECnt (by decide) (by decide)]; simp [p6],
      by simp only [p20, p19, p18, Env.set_ne _ _ (by decide : vEpA ≠ vEpsDen), Env.set_ne _ _ (by decide : vEpA ≠ vEpsNum), Env.set_ne _ _ (by decide : vEpA ≠ vEpsSgn)]
         rw [hp17 vEpA (by decide) (by decide) (by decide) (by decide) (by decide)]
         simp only [p16, Env.set_ne _ _ (by decide : vEpA ≠ vLen)]
         rw [hp15 vEpA (by decide) (by decide) (by decide) (by decide) (by decide)]
         simp only [p14, p13, Env.set_ne _ _ (by decide : vEpA ≠ vRowLen), Env.set_ne _ _ (by decide : vEpA ≠ vLen)]
         rw [hp12 vEpA (by decide) (by decide) (by decide)]
         simp only [p11, Env.set_ne _ _ (by decide : vEpA ≠ vLen)]; exact hEp10,
      by simp only [p20, p19, p18, Env.set_ne _ _ (by decide : vCapA ≠ vEpsDen), Env.set_ne _ _ (by decide : vCapA ≠ vEpsNum), Env.set_ne _ _ (by decide : vCapA ≠ vEpsSgn)]
         rw [hp17 vCapA (by decide) (by decide) (by decide) (by decide) (by decide)]
         simp only [p16, Env.set_ne _ _ (by decide : vCapA ≠ vLen)]
         rw [hp15 vCapA (by decide) (by decide) (by decide) (by decide) (by decide)]
         simp only [p14, p13, Env.set_ne _ _ (by decide : vCapA ≠ vRowLen), Env.set_ne _ _ (by decide : vCapA ≠ vLen)]; exact hCap12,
      by simp only [p20, p19, p18, Env.set_ne _ _ (by decide : vDemA ≠ vEpsDen), Env.set_ne _ _ (by decide : vDemA ≠ vEpsNum), Env.set_ne _ _ (by decide : vDemA ≠ vEpsSgn)]
         rw [hp17 vDemA (by decide) (by decide) (by decide) (by decide) (by decide)]
         simp only [p16, Env.set_ne _ _ (by decide : vDemA ≠ vLen)]; exact hDem15,
      by simp only [p20, p19, p18, Env.set_ne _ _ (by decide : vStA ≠ vEpsDen), Env.set_ne _ _ (by decide : vStA ≠ vEpsNum), Env.set_ne _ _ (by decide : vStA ≠ vEpsSgn)]; exact hSt17,
      by simp [p20, p19, p18], by simp [p20, p19], by simp [p20]⟩
  obtain ⟨envP, kP, hParse, hkP, hN_P, hM_P, hK_P, hVC_P, hEC_P, hEp_P, hCap_P, hDem_P, hSt_P, hES_P, hEN_P, hED_P⟩ := hparse
  -- Step 2: header validity
  have hV_iff : vList.length = n ↔ G.vertexSet = Set.univ := by rw [code_set_fin_eq_univ_iff]; simp [vList, Finset.length_sort]
  have hE_iff : eList.length = m ↔ G.edgeSet = Set.univ := by rw [code_set_fin_eq_univ_iff]; simp [eList, Finset.length_sort]
  have hEps_iff : (epsSgn = 0 ∧ 1 ≤ epsNum ∧ epsNum ≤ epsDen) ↔ (0 < eps ∧ eps ≤ 1) := by
    rw [rat_pos_le_one_iff eps]; dsimp only [epsSgn, epsNum, epsDen]
    constructor
    · rintro ⟨hs, h1, h2⟩; refine ⟨?_, h1, h2⟩; intro hlt; simp [hlt] at hs
    · rintro ⟨hnn, h1, h2⟩; refine ⟨?_, h1, h2⟩; simp [hnn]
  let hdrOk : Prop := G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧ 1 ≤ k ∧ 0 < eps ∧ eps ≤ 1
  let vHdr : ℕ := if hdrOk then 1 else 0
  let envV := envP.set vValid vHdr
  have hSetV : Exec [] W (.setVar vValid
      (.bin .and (.bin .eq (.var vVCnt) (.var vN))
        (.bin .and (.bin .eq (.var vECnt) (.var vM))
          (.bin .and (.bin .le (.lit 1) (.var vK))
            (.bin .and (.bin .eq (.var vEpsSgn) (.lit 0))
              (.bin .and (.bin .le (.lit 1) (.var vEpsNum))
                (.bin .le (.var vEpsNum) (.var vEpsDen))))))))
      ⟨envP, hp4, [], []⟩ ⟨envV, hp4, [], []⟩ 1 := by
    refine .setVar _ ?_
    simp only [evalExpr, evalBinOp, hVC_P, hN_P, hEC_P, hM_P, hK_P, hES_P, hEN_P, hED_P, h1W,
      show 0 < W by omega, show vList.length < W by omega, show n < W by omega,
      show eList.length < W by omega, show m < W by omega, show k < W by omega,
      show epsSgn < W by omega, show epsNum < W by omega, show epsDen < W by omega, ↓reduceIte]
    have hok : hdrOk ↔ (vList.length = n ∧ eList.length = m ∧ 1 ≤ k ∧ epsSgn = 0 ∧ 1 ≤ epsNum ∧ epsNum ≤ epsDen) := by
      dsimp only [hdrOk]; rw [hV_iff, hE_iff, ← hEps_iff]
    by_cases h1 : vList.length = n
    · by_cases h2 : eList.length = m
      · by_cases h3 : 1 ≤ k
        · by_cases h4 : epsSgn = 0
          · by_cases h5 : 1 ≤ epsNum
            · by_cases h6 : epsNum ≤ epsDen <;> simp [vHdr, hok, h1, h2, h3, h4, h5, h6]
            · simp [vHdr, hok, h1, h2, h3, h4, h5]
          · simp [vHdr, hok, h1, h2, h3, h4]
        · simp [vHdr, hok, h1, h2, h3]
      · simp [vHdr, hok, h1, h2]
    · simp [vHdr, hok, h1]
  -- Step 3: validate caps + starting flow + balance while computing `vMval = commMaxM cap dem start`
  have hValidate : ∃ envD hpD kD,
      Exec [] W (.ifThenElse (.var vValid) (.seq checkCapsStmt checkCommFlowStmt) .skip)
        ⟨envV, hp4, [], []⟩ ⟨envD, hpD, [], []⟩ kD ∧
      kD ≤ 2 * vList.length + 8 * eList.length + 20 * k * (1 + 2 * n) + 18 * k * (1 + eCard) + 25 ∧
      hpD[0]? = some epFlat.toArray ∧ hpD[1]? = some capList.toArray ∧
      hpD[2]? = some demRows.flatten.toArray ∧ hpD[3]? = some startRows.flatten.toArray ∧
      envD vValid = (if isValidComm x then 1 else 0) ∧
      (isValidComm x = true → envD vMval = commMaxM cap dem start) ∧
      (∀ z, z ≠ vMval → z ≠ vValid → z ≠ vIdx → z ≠ vPos → z ≠ vA → z ≠ vB → z ≠ vC →
        z ≠ vTmp → z ≠ vInP → z ≠ vInN → z ≠ vI → z ≠ vJ → envD z = envP z) := by
    by_cases hH : hdrOk
    · obtain ⟨hV, hE, hk1, hePos, heLe⟩ := hH
      have hv1 : envV vValid = 1 := by simp [envV, vHdr, hdrOk, hV, hE, hk1, hePos, heLe]
      have hvL : vList.length = n := hV_iff.mpr hV
      have heL : eList.length = m := hE_iff.mpr hE
      have heC : eCard = m := by dsimp only [eCard]; rw [← code_set_fin_eq_univ_iff]; exact hE
      obtain ⟨envC, kC, hCaps, hkC, hv01C, hvIffC, hMvC, hpresC⟩ :=
        checkCapsStmt_exec (W := W) (m := m) (caps := capList) (env0 := envV) (heap := hp4)
          h1W (by omega) (by rw [hcapLen, heC])
          (fun v hv => by
            have := hmem v (by simp only [List.mem_append, List.mem_cons]; left; left; left; right; right; exact hv)
            omega) rfl
          (by simp [envV, hM_P]) (by simp [envV, hCap_P]) hv1
      have hsortE := code_edgeSet_sort_full hE
      let tailF : Fin m → Fin n := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1
      let headF : Fin m → Fin n := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2
      let startF : Fin k → Fin m → ℕ := fun i e => start i ⟨e, hE ▸ Set.mem_univ e⟩
      have hep_eq : epFlat = (List.ofFn fun e : Fin m => [(tailF e).val, (headF e).val]).flatten := by
        dsimp only [epFlat]; rw [hsortE, List.map_map]; congr 1
        apply List.ext_getElem (by simp); intro i _ _; simp [tailF, headF]
      have hst_eq : startRows.flatten = (List.ofFn fun i : Fin k => List.ofFn (startF i)).flatten := by
        dsimp only [startRows]; congr 1; apply List.ofFn_inj.mpr; funext i
        rw [hsortE, List.map_map]
        apply List.ext_getElem (by simp); intro j _ _; simp [startF]
      have hCapFoldLe : capList.foldl max 0 ≤ inputMetric x :=
        foldl_max_le (Nat.zero_le _) fun w hw =>
          hmem w (by simp only [List.mem_append, List.mem_cons]; left; left; left; right; right; exact hw)
      have hStLeB : ∀ i e, startF i e ≤ inputMetric x := fun i e => by
        have hr : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map (start i) ∈ startRows :=
          List.mem_ofFn.mpr ⟨i, rfl⟩
        exact hstVal _ hr _ (List.mem_map_of_mem (by simp))
      have hDemLeB : ∀ i v, (dem i v).natAbs ≤ inputMetric x := fun i v => by
        have hr : (List.ofFn fun u : Fin n => [if dem i u < 0 then 1 else 0, (dem i u).natAbs]).flatten ∈ demRows :=
          List.mem_ofFn.mpr ⟨i, rfl⟩
        exact hdemVal _ hr _ (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨v, rfl⟩, by simp⟩)
      have hWbig : (m + 2) * inputMetric x + 2 * k * n + k * m + 4 * n + 4 * m + 2 * k + 20 < W := by
        have h1 : (m + 2) * inputMetric x ≤ (inputMetric x + 2) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        have h2 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
        have h3 : 2 * k * n ≤ inputMetric x := by
          have h3a : k * (2 * n) ≤ k * (1 + 2 * n) := Nat.mul_le_mul_left k (by omega)
          have h3b : 2 * k * n = k * (2 * n) := by ring
          omega
        have h4 : k * m ≤ inputMetric x := by
          have h4a : k * eCard ≤ k * (1 + eCard) := Nat.mul_le_mul_left k (by omega)
          have h4b : k * (1 + eCard) ≤ inputMetric x := by omega
          rw [heC] at h4a h4b; omega
        omega
      have hMvC_le : envC vValid = 1 → envC vMval ≤ inputMetric x := fun hc1 => by
        rw [hMvC hc1]; exact hCapFoldLe
      obtain ⟨envD, inP, inN, kF, hF, hkF, hv01D, hvIffD, hMvD, hpresF⟩ :=
        checkCommFlowStmt_exec (B := inputMetric x) (tail := tailF) (head := headF) (dem := dem) (start := startF)
          (capL := capList) (epF := epFlat) (demF := demRows.flatten) (startF := startRows.flatten)
          (mv0 := envC vMval)
          hWbig hMvC_le hStLeB hDemLeB hep_eq rfl hst_eq
          (by rw [hpresC vN (by decide) (by decide) (by decide) (by decide)]; simp [envV, hN_P])
          (by rw [hpresC vM (by decide) (by decide) (by decide) (by decide)]; simp [envV, hM_P])
          (by rw [hpresC vK (by decide) (by decide) (by decide) (by decide)]; simp [envV, hK_P])
          (by rw [hpresC vEpA (by decide) (by decide) (by decide) (by decide)]; simp [envV, hEp_P])
          (by rw [hpresC vDemA (by decide) (by decide) (by decide) (by decide)]; simp [envV, hDem_P])
          (by rw [hpresC vStA (by decide) (by decide) (by decide) (by decide)]; simp [envV, hSt_P])
          rfl hv01C
      have hv_iff : envD vValid = 1 ↔ isValidComm x = true := by
        rw [hvIffD, hvIffC]
        have hcap_eq : capList = List.ofFn fun i : Fin m => cap ⟨i, hE ▸ Set.mem_univ i⟩ := by
          dsimp only [capList]; rw [hsortE, List.map_map]
          apply List.ext_getElem (by simp); intro i _ _; simp
        have hsumEq : ∀ (i : Fin k) (v : Fin n),
            (∑ e : G.edgeSet, if (G.endpoints e).2 = v then start i e else 0) =
              (∑ e : Fin m, if headF e = v then startF i e else 0) ∧
            (∑ e : G.edgeSet, if (G.endpoints e).1 = v then start i e else 0) =
              (∑ e : Fin m, if tailF e = v then startF i e else 0) := by
          intro i v
          let eEquiv : G.edgeSet ≃ Fin m := Equiv.ofBijective (fun e => e.1)
            ⟨fun a b h => Subtype.ext h, fun e => ⟨⟨e, hE ▸ Set.mem_univ e⟩, rfl⟩⟩
          exact ⟨Fintype.sum_equiv eEquiv _ _ (fun e => by simp [headF, startF, eEquiv]),
            Fintype.sum_equiv eEquiv _ _ (fun e => by simp [tailF, startF, eEquiv])⟩
        simp only [isValidComm, x, decide_eq_true_eq]
        constructor
        · rintro ⟨hcaps, hst', hbal'⟩
          refine ⟨hV, hE, hk1, hePos, heLe, fun e => ?_, fun i e => hst' i e.1, fun i v => ?_⟩
          · have h1 := hcaps e.1.val e.1.isLt
            have hget : capList[e.1.val]'(by omega) = cap e := by simp only [hcap_eq, List.getElem_ofFn]
            rwa [hget] at h1
          · rw [(hsumEq i v).1, (hsumEq i v).2]; exact hbal' i v
        · rintro ⟨_, _, _, _, _, hcaps, hst', hbal'⟩
          refine ⟨fun i hi => ?_, fun i e => hst' i ⟨e, hE ▸ Set.mem_univ e⟩, fun i v => ?_⟩
          · have hget : capList[i]'(by omega) = cap ⟨⟨i, hi⟩, hE ▸ Set.mem_univ _⟩ := by simp only [hcap_eq, List.getElem_ofFn]
            rw [hget]; exact hcaps _
          · have := hbal' i v; rwa [(hsumEq i v).1, (hsumEq i v).2] at this
      have hvD_eq : envD vValid = if isValidComm x then 1 else 0 := by
        by_cases h : isValidComm x = true
        · rw [if_pos h, hv_iff.mpr h]
        · rw [if_neg h]; have : envD vValid ≠ 1 := fun h1 => h (hv_iff.mp h1); omega
      have hMvD_eq : isValidComm x = true → envD vMval = commMaxM cap dem start := by
        intro hv
        have h1D : envD vValid = 1 := hv_iff.mpr hv
        have h1C : envC vValid = 1 := (hvIffD.mp h1D).1
        rw [hMvD h1D, hMvC h1C]
        have hcapFold : capList.foldl max 0 = sSup (Set.range cap) := by
          have := foldl_max_eq_max_sSup cap capList 0 (fun w => by
            dsimp only [capList]; simp only [List.mem_map, Finset.mem_sort, Set.Finite.mem_toFinset,
              Set.mem_univ, true_and, Set.mem_range])
          simpa using this
        have hstRange : Set.range (fun p : Fin k × Fin m => startF p.1 p.2) =
            Set.range (fun p : Fin k × G.edgeSet => start p.1 p.2) := by
          ext w; simp only [Set.mem_range, Prod.exists, startF]
          constructor
          · rintro ⟨i, e, rfl⟩; exact ⟨i, ⟨e, hE ▸ Set.mem_univ e⟩, rfl⟩
          · rintro ⟨i, e, rfl⟩; exact ⟨i, e.1, rfl⟩
        rw [hcapFold, hstRange]; rfl
      have hkBound : k * (20 * n + 18 * m + 12) ≤ 20 * k * (1 + 2 * n) + 18 * k * (1 + eCard) := by
        rw [heC]
        have e1 : 20 * k * (1 + 2 * n) + 18 * k * (1 + m) = 40 * (k * n) + 18 * (k * m) + 38 * k := by ring
        have e2 : k * (20 * n + 18 * m + 12) = 20 * (k * n) + 18 * (k * m) + 12 * k := by ring
        omega
      refine ⟨envD, [epFlat.toArray, capList.toArray, demRows.flatten.toArray, startRows.flatten.toArray, inP, inN], _,
        .ifTrue (v := 1) (by simp [evalExpr, hv1, h1W]) (by decide) (.seq hCaps hF),
        by omega, rfl, rfl, rfl, rfl, hvD_eq, hMvD_eq, fun z h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' h11' h12' => ?_⟩
      rw [hpresF z h9' h10' h11' h12' h4' h5' h6' h7' h8' h2' h1', hpresC z h1' h2' h3' h5']
      simp [envV, Env.set_ne _ _ h2']
    · have hv0 : envV vValid = 0 := by simp [envV, vHdr, hH]
      have hnot : isValidComm x ≠ true := by
        intro h; apply hH; simp only [isValidComm, x, decide_eq_true_eq] at h
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
      refine ⟨envV, hp4, 2, .ifFalse (by simp [evalExpr, hv0, show 0 < W by omega]) (.skip _),
        by omega, rfl, rfl, rfl, rfl, by rw [hv0, if_neg hnot], fun h => absurd h hnot,
        fun z _ h2' _ _ _ _ _ _ _ _ _ _ => by simp [envV, Env.set_ne _ _ h2']⟩
  obtain ⟨envD, hpD, kD, hValExec, hkD, hhp0, hhp1, hhp2, hhp3, hvD_eq, hMvD_eq, hpresD⟩ := hValidate
  -- Step 4: valid vs invalid branch
  by_cases hval : isValidComm x = true
  · have hall := hval; simp only [isValidComm, x, decide_eq_true_eq] at hall
    obtain ⟨hV, hE, hk1, hePos, heLe, hcaps, hst, hbal⟩ := hall
    obtain ⟨_, heN1, heNle⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
    have hsortE := code_edgeSet_sort_full hE
    have heL : eList.length = m := hE_iff.mpr hE
    have heC : eCard = m := by dsimp only [eCard]; rw [← code_set_fin_eq_univ_iff]; exact hE
    have hd_eq : commDataOf x = mkCommData cap dem start eps hE := by
      unfold commDataOf; dsimp only [x]; rw [dif_pos hval]
    set M := commMaxM cap dem start
    set Meff := max 1 M
    set U := Meff * epsDen
    set epsInt := epsNum * Meff
    set maxV := commMaxVal x
    have hM_le : M ≤ inputMetric x := by
      dsimp only [M, commMaxM]
      refine max_le (sSup_range_le _ fun e => hmem (cap e) (by
        simp only [List.mem_append, List.mem_cons]; left; left; left; right; right; exact List.mem_map_of_mem (by simp))) (max_le
        (sSup_range_le _ fun p => hdemVal _ (List.mem_ofFn.mpr ⟨p.1, rfl⟩) _
          (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨p.2, rfl⟩, by simp⟩))
        (sSup_range_le _ fun p => hstVal _ (List.mem_ofFn.mpr ⟨p.1, rfl⟩) _
          (List.mem_map_of_mem (by simp))))
    have hMeff1 : 1 ≤ Meff := le_max_left 1 M
    have hMeff_le : Meff ≤ inputMetric x + 2 := by dsimp only [Meff]; omega
    have hDen1 : 1 ≤ epsDen := eps.den_pos
    have hU_le2 : U ≤ (inputMetric x + 2) ^ 2 := by dsimp only [U]; rw [sq]; exact Nat.mul_le_mul hMeff_le (by omega)
    have hEps_le2 : epsInt ≤ (inputMetric x + 2) ^ 2 := by dsimp only [epsInt]; rw [sq]; exact Nat.mul_le_mul (by omega) hMeff_le
    have hepsInt1 : 1 ≤ epsInt := Nat.mul_pos heN1 hMeff1
    have hepsInt_le : epsInt ≤ U := by
      dsimp only [epsInt, U, epsNum, epsDen]; calc eps.num.natAbs * Meff ≤ eps.den * Meff := Nat.mul_le_mul_right Meff heNle
        _ = Meff * eps.den := Nat.mul_comm _ _
    have hpow26 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hpow36 : (inputMetric x + 2) ^ 3 ≤ (inputMetric x + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hkn_le : k * n ≤ inputMetric x := by
      have h1 : k * n ≤ k * (1 + 2 * n) := Nat.mul_le_mul_left k (by omega)
      omega
    have hkm_le : k * m ≤ inputMetric x := by
      have h1 : k * eCard ≤ k * (1 + eCard) := Nat.mul_le_mul_left k (by omega)
      have h2 : k * (1 + eCard) ≤ inputMetric x := by omega
      rw [heC] at h1 h2; omega
    have hmaxV_le : maxV ≤ 10 * inputMetric x + 20 := by
      change n + 4 * m + 2 * k + 2 * k * n + k * m + 12 + M + epsDen ≤ 10 * inputMetric x + 20
      have h2kn : 2 * k * n = 2 * (k * n) := by ring
      omega
    have hcond1 : evalExpr W envD (.var vValid) = some 1 := by simp [evalExpr, hvD_eq, hval, h1W]
    have hN_D : envD vN = n := by rw [hpresD vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hN_P]
    have hM_D : envD vM = m := by rw [hpresD vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hM_P]
    have hK_D : envD vK = k := by rw [hpresD vK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hK_P]
    have hEp_D : envD vEpA = 0 := by rw [hpresD vEpA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hEp_P]
    have hCap_D : envD vCapA = 1 := by rw [hpresD vCapA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hCap_P]
    have hDem_D : envD vDemA = 2 := by rw [hpresD vDemA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hDem_P]
    have hSt_D : envD vStA = 3 := by rw [hpresD vStA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hSt_P]
    have hEN_D : envD vEpsNum = epsNum := by rw [hpresD vEpsNum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hEN_P]
    have hED_D : envD vEpsDen = epsDen := by rw [hpresD vEpsDen (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hED_P]
    have hMv_D : envD vMval = M := hMvD_eq hval
    obtain ⟨eS, hScale, _, hU_S, hEps_S, hpresS⟩ := computeScaleStmt_exec (W := W) (M := M) (eN := epsNum) (eD := epsDen)
      (env := envD) (heap := hpD) h1W (by omega) (by omega) (by omega)
      (show max 1 M * epsDen < W by change U < W; omega)
      (show epsNum * max 1 M < W by change epsInt < W; omega) hMv_D hEN_D hED_D
    let eMV := eS.set vMaxV maxV
    have hMaxV_eq : n + 4 * m + 2 * k + (2 * (k * n) + (k * m + 12)) + (M + epsDen) = maxV := by
      dsimp only [maxV, commMaxVal, M, epsDen, x]; ring
    have hSetMV : Exec [] W (.setVar vMaxV (.bin .add
        (.bin .add
          (.bin .add (.bin .add (.var vN) (.bin .mul (.lit 4) (.var vM)))
            (.bin .mul (.lit 2) (.var vK)))
          (.bin .add (.bin .mul (.lit 2) (.bin .mul (.var vK) (.var vN)))
            (.bin .add (.bin .mul (.var vK) (.var vM)) (.lit 12))))
        (.bin .add (.var vMval) (.var vEpsDen)))) ⟨eS, hpD, [], []⟩ ⟨eMV, hpD, [], []⟩ 1 :=
      .setVar _ (by
        simp [evalExpr, evalBinOp, hpresS vN (by decide) (by decide) (by decide),
          hpresS vM (by decide) (by decide) (by decide), hpresS vK (by decide) (by decide) (by decide),
          hpresS vMval (by decide) (by decide) (by decide), hpresS vEpsDen (by decide) (by decide) (by decide),
          hN_D, hM_D, hK_D, hMv_D, hED_D, show n < W by omega, show m < W by omega, show k < W by omega,
          show 4 < W by omega, show 2 < W by omega, show 12 < W by omega, show M < W by omega,
          show epsDen < W by omega, show 4 * m < W by omega, show n + 4 * m < W by omega,
          show 2 * k < W by omega, show n + 4 * m + 2 * k < W by omega,
          show k * n < W by omega, show 2 * (k * n) < W by omega, show k * m < W by omega,
          show k * m + 12 < W by omega, show 2 * (k * n) + (k * m + 12) < W by omega,
          show n + 4 * m + 2 * k + (2 * (k * n) + (k * m + 12)) < W by omega,
          show M + epsDen < W by omega, hMaxV_eq, show maxV < W by omega])
    set pExp := 4 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1)
    set Nv := 2 + k + k * n + k * m + U
    set Rv := 2 * max Nv pExp
    set clP := Nat.clog 2 pExp
    set sz := ((k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1) * pExp * 2
    set logS := Nat.clog 2 Rv + 1
    have hR_eq : PublicInput.R (commInputOf x) = Rv := by change (commDataOf x).R = Rv; rw [hd_eq]; rfl
    have hlog_eq : logScale (commInputOf x) = logS := by unfold logScale; rw [hR_eq]
    have hsz_eq : PublicInput.size (commInputOf x) = sz := by
      change (((commDataOf x).k + (commDataOf x).k * (commDataOf x).n) +
        (commDataOf x).k * (commDataOf x).m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 (commDataOf x).pExp + 4)) +
        (commDataOf x).m * (1 + (Nat.clog 2 (commDataOf x).pExp + 4)) + 1) * (commDataOf x).pExp *
        (Nat.sqrt (1 / 1) + 1) = sz
      rw [hd_eq]; dsimp only [mkCommData, KCommodityData.pExp, sz, clP, pExp, U, epsInt, Meff, M, epsDen, epsNum]
      have hsq11 : Nat.sqrt (1 / 1) + 1 = 2 := by decide
      rw [hsq11]; ring
    have hr_eq : commBitsOf bits x = bits.factor * sz * logS ^ bits.degree := by
      unfold commBitsOf Budget.eval; rw [if_pos hval, hsz_eq, hlog_eq]
    have hq_le : U / epsInt ≤ inputMetric x + 2 := by
      dsimp only [U, epsInt]; rw [Nat.mul_comm epsNum, Nat.mul_div_mul_left _ _ (by omega : 0 < Meff)]
      exact (Nat.div_le_self _ _).trans (by omega)
    have hp_bound : pExp ≤ 16 * (inputMetric x + 2) ^ 2 := by
      have hcl : Nat.clog 2 (m + 2) ≤ m + 2 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
      calc 4 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1)
          ≤ 4 * (2 * (inputMetric x + 2)) * (2 * (inputMetric x + 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
        _ = 16 * (inputMetric x + 2) ^ 2 := by ring
    have hRv_bound : Rv ≤ 32 * (inputMetric x + 2) ^ 2 := by
      have hkn2 : k * n ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hkm2 : k * m ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hlin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
        have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide)
        simpa only [pow_one] using this
      dsimp only [Rv, Nv]; omega
    have hsz_bound : sz ≤ 2048 * (inputMetric x + 2) ^ 6 := by
      have hclP : clP ≤ 16 * (inputMetric x + 2) ^ 2 :=
        ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le).trans hp_bound
      have h1p2 : 1 ≤ (inputMetric x + 2) ^ 2 := Nat.pow_pos (by omega)
      have hkn2 : k * n ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hkm2 : k * m ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hlin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
        have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide)
        simpa only [pow_one] using this
      have hbr : (k + k * n) + k * m * (clP + 5) + m * (clP + 5) + 1 ≤ 64 * (inputMetric x + 2) ^ 4 := by
        have h1 : k * m * (clP + 5) ≤ (inputMetric x + 2) ^ 2 * (21 * (inputMetric x + 2) ^ 2) := Nat.mul_le_mul hkm2 (by omega)
        have h2 : m * (clP + 5) ≤ (inputMetric x + 2) ^ 2 * (21 * (inputMetric x + 2) ^ 2) := Nat.mul_le_mul (by omega) (by omega)
        have h3 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        have h4 : (inputMetric x + 2) ^ 2 * (21 * (inputMetric x + 2) ^ 2) = 21 * (inputMetric x + 2) ^ 4 := by ring
        omega
      calc sz ≤ (64 * (inputMetric x + 2) ^ 4) * (16 * (inputMetric x + 2) ^ 2) * 2 :=
            Nat.mul_le_mul_right 2 (Nat.mul_le_mul hbr hp_bound)
        _ = 2048 * (inputMetric x + 2) ^ 6 := by ring
    have hB_ok : 2 * Rv + 4 * sz + 4 * logS ^ bits.degree + 4 * bits.factor +
        bits.factor * sz * logS ^ bits.degree + 20 < W := by
      rw [hW_def, hlog_eq, hr_eq]; omega
    obtain ⟨eB, kB, hBExec, hkB, hBitsB, hpresB⟩ :=
      computeCommBitsStmt_exec (env := eMV) (heap := hpD) bits
        (by simp [eMV, hpresS vN (by decide) (by decide) (by decide), hN_D])
        (by simp [eMV, hpresS vM (by decide) (by decide) (by decide), hM_D])
        (by simp [eMV, hpresS vK (by decide) (by decide) (by decide), hK_D])
        (by simp [eMV, hU_S, U, Meff]) (by simp [eMV, hEps_S, epsInt, Meff]) hepsInt1 hepsInt_le hk1 hB_ok
    have hB_N : eB vN = n := by rw [hpresB vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vN (by decide) (by decide) (by decide), hN_D]
    have hB_M : eB vM = m := by rw [hpresB vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vM (by decide) (by decide) (by decide), hM_D]
    have hB_K : eB vK = k := by rw [hpresB vK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vK (by decide) (by decide) (by decide), hK_D]
    have hB_U : eB vU = U := by rw [hpresB vU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hU_S, U, Meff]
    have hB_Eps : eB vEps = epsInt := by rw [hpresB vEps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hEps_S, epsInt, Meff]
    have hB_MV : eB vMaxV = maxV := by rw [hpresB vMaxV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV]
    have hB_Ep : eB vEpA = 0 := by rw [hpresB vEpA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vEpA (by decide) (by decide) (by decide), hEp_D]
    have hB_Cap : eB vCapA = 1 := by rw [hpresB vCapA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vCapA (by decide) (by decide) (by decide), hCap_D]
    have hB_Dem : eB vDemA = 2 := by rw [hpresB vDemA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vDemA (by decide) (by decide) (by decide), hDem_D]
    have hB_St : eB vStA = 3 := by rw [hpresB vStA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vStA (by decide) (by decide) (by decide), hSt_D]
    let rVal := commBitsOf bits x
    have hrValW : rVal < W := by change commBitsOf bits x < WPreComm bits x; unfold WPreComm; omega
    have hBitsB' : eB vBits = rVal := by rw [hBitsB]; exact hr_eq.symm
    let prefM := [rVal, 4, 1, k, m, maxV]
    let secLen := 9 + 4 * m + 2 * k + (3 * (k * n) + 3 * (k * m))
    have w1 : Exec [] W (.writeOut (.var vBits)) ⟨eB, hpD, [], []⟩ ⟨eB, hpD, [], [rVal]⟩ 1 := .writeOut _ (by simp [evalExpr, hBitsB', hrValW])
    have w2 : Exec [] W (.writeOut (.lit 4)) ⟨eB, hpD, [], [rVal]⟩ ⟨eB, hpD, [], [rVal, 4]⟩ 1 := .writeOut _ (by simp [evalExpr, show 4 < W by omega])
    have w3 : Exec [] W (.writeOut (.lit 1)) ⟨eB, hpD, [], [rVal, 4]⟩ ⟨eB, hpD, [], [rVal, 4, 1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
    have w4 : Exec [] W (.writeOut (.var vK)) ⟨eB, hpD, [], [rVal, 4, 1]⟩ ⟨eB, hpD, [], [rVal, 4, 1, k]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_K, show k < W by omega])
    have w5 : Exec [] W (.writeOut (.var vM)) ⟨eB, hpD, [], [rVal, 4, 1, k]⟩ ⟨eB, hpD, [], [rVal, 4, 1, k, m]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_M, show m < W by omega])
    have w5' : Exec [] W (.writeOut (.var vMaxV)) ⟨eB, hpD, [], [rVal, 4, 1, k, m]⟩ ⟨eB, hpD, [], prefM⟩ 1 := .writeOut _ (by simp [evalExpr, hB_MV, show maxV < W by omega, prefM])
    have w6 : Exec [] W (.writeOut (.bin .add (.bin .add (.bin .add (.lit 9) (.bin .mul (.lit 4) (.var vM)))
        (.bin .mul (.lit 2) (.var vK)))
        (.bin .add (.bin .mul (.lit 3) (.bin .mul (.var vK) (.var vN)))
          (.bin .mul (.lit 3) (.bin .mul (.var vK) (.var vM))))))
        ⟨eB, hpD, [], prefM⟩ ⟨eB, hpD, [], prefM ++ [secLen]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, evalBinOp, hB_M, hB_K, hB_N, show 9 < W by omega, show 4 < W by omega,
        show 2 < W by omega, show 3 < W by omega, show m < W by omega, show k < W by omega, show n < W by omega,
        show 4 * m < W by omega, show 9 + 4 * m < W by omega, show 2 * k < W by omega,
        show 9 + 4 * m + 2 * k < W by omega, show k * n < W by omega, show 3 * (k * n) < W by omega,
        show k * m < W by omega, show 3 * (k * m) < W by omega, show 3 * (k * n) + 3 * (k * m) < W by omega,
        show secLen < W by omega, secLen])
    have w7 : Exec [] W (.writeOut (.bin .add (.lit 2) (.bin .mul (.lit 2) (.var vK))))
        ⟨eB, hpD, [], prefM ++ [secLen]⟩ ⟨eB, hpD, [], prefM ++ [secLen] ++ [2 + 2 * k]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, evalBinOp, hB_K, show 2 < W by omega, show k < W by omega,
        show 2 * k < W by omega, show 2 + 2 * k < W by omega])
    have w8 : Exec [] W (.writeOut (.lit 1)) ⟨eB, hpD, [], prefM ++ [secLen] ++ [2 + 2 * k]⟩
        ⟨eB, hpD, [], prefM ++ [secLen] ++ [2 + 2 * k] ++ [1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
    have w9 : Exec [] W (.writeOut (.lit 5)) ⟨eB, hpD, [], prefM ++ [secLen] ++ [2 + 2 * k] ++ [1]⟩
        ⟨eB, hpD, [], prefM ++ [secLen] ++ [2 + 2 * k] ++ [1] ++ [5]⟩ 1 := .writeOut _ (by simp [evalExpr, show 5 < W by omega])
    have w10 : Exec [] W (.writeOut (.var vN)) ⟨eB, hpD, [], prefM ++ [secLen] ++ [2 + 2 * k] ++ [1] ++ [5]⟩
        ⟨eB, hpD, [], prefM ++ [secLen] ++ [2 + 2 * k] ++ [1] ++ [5] ++ [n]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_N, show n < W by omega])
    have w11 : Exec [] W (.writeOut (.var vM)) ⟨eB, hpD, [], prefM ++ [secLen] ++ [2 + 2 * k] ++ [1] ++ [5] ++ [n]⟩
        ⟨eB, hpD, [], prefM ++ [secLen] ++ [2 + 2 * k] ++ [1] ++ [5] ++ [n] ++ [m]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_M, show m < W by omega])
    have w12 : Exec [] W (.writeOut (.var vK)) ⟨eB, hpD, [], prefM ++ [secLen] ++ [2 + 2 * k] ++ [1] ++ [5] ++ [n] ++ [m]⟩
        ⟨eB, hpD, [], prefM ++ [secLen] ++ [2 + 2 * k] ++ [1] ++ [5] ++ [n] ++ [m] ++ [k]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_K, show k < W by omega])
    have w13 : Exec [] W (.writeOut (.var vU)) ⟨eB, hpD, [], prefM ++ [secLen] ++ [2 + 2 * k] ++ [1] ++ [5] ++ [n] ++ [m] ++ [k]⟩
        ⟨eB, hpD, [], prefM ++ [secLen] ++ [2 + 2 * k] ++ [1] ++ [5] ++ [n] ++ [m] ++ [k] ++ [U]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_U, show U < W by omega])
    have w14 : Exec [] W (.writeOut (.var vEps)) ⟨eB, hpD, [], prefM ++ [secLen] ++ [2 + 2 * k] ++ [1] ++ [5] ++ [n] ++ [m] ++ [k] ++ [U]⟩
        ⟨eB, hpD, [], prefM ++ [secLen] ++ [2 + 2 * k] ++ [1] ++ [5] ++ [n] ++ [m] ++ [k] ++ [U] ++ [epsInt]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hB_Eps, show epsInt < W by omega])
    let pref0 := prefM ++ [secLen] ++ [2 + 2 * k] ++ [1] ++ [5] ++ [n] ++ [m] ++ [k] ++ [U] ++ [epsInt]
    let tailFn : Fin m → ℕ := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1.val
    let headFn : Fin m → ℕ := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2.val
    let capFn : Fin m → ℕ := fun e => cap ⟨e, hE ▸ Set.mem_univ e⟩
    have hep_eq : epFlat = (List.ofFn fun e : Fin m => [tailFn e, headFn e]).flatten := by
      dsimp only [epFlat]; rw [hsortE, List.map_map]; congr 1
      apply List.ext_getElem (by simp); intro i _ _; simp [tailFn, headFn]
    have hcap_eq : capList = List.ofFn capFn := by
      dsimp only [capList]; rw [hsortE, List.map_map]
      apply List.ext_getElem (by simp); intro i _ _; simp [capFn]
    have hmul3 : ∀ v, v ≤ inputMetric x → v * U < W := fun v hv => by
      have h1 : v * U ≤ (inputMetric x + 2) * (inputMetric x + 2) ^ 2 := Nat.mul_le_mul (by omega) hU_le2
      have h2 : (inputMetric x + 2) * (inputMetric x + 2) ^ 2 = (inputMetric x + 2) ^ 3 := by ring
      omega
    obtain ⟨eE, kE, hEdge, hkE, hpresE⟩ := emitEdgeSectionStmt_exec (W := W) (m := m) (U := U) (pref := pref0)
      (by omega) (by omega) hep_eq hcap_eq
      (fun v hv => by
        have := hmem v (by simp only [List.mem_append, List.mem_cons]; left; left; left; left; right; right; exact hv)
        omega)
      (fun v hv => by
        have hvle := hmem v (by simp only [List.mem_append, List.mem_cons]; left; left; left; right; right; exact hv)
        exact ⟨by omega, hmul3 v hvle⟩)
      hhp0 hhp1 hB_M hB_Ep hB_Cap hB_U
    have hE_N : eE vN = n := by rw [hpresE vN (by decide) (by decide) (by decide) (by decide) (by decide), hB_N]
    have hE_M : eE vM = m := by rw [hpresE vM (by decide) (by decide) (by decide) (by decide) (by decide), hB_M]
    have hE_K : eE vK = k := by rw [hpresE vK (by decide) (by decide) (by decide) (by decide) (by decide), hB_K]
    have hE_U : eE vU = U := by rw [hpresE vU (by decide) (by decide) (by decide) (by decide) (by decide), hB_U]
    have hE_Dem : eE vDemA = 2 := by rw [hpresE vDemA (by decide) (by decide) (by decide) (by decide) (by decide), hB_Dem]
    have hE_St : eE vStA = 3 := by rw [hpresE vStA (by decide) (by decide) (by decide) (by decide) (by decide), hB_St]
    let pref1 := pref0 ++ [m] ++ (List.ofFn fun e : Fin m => [3, tailFn e, headFn e, capFn e * U]).flatten
    -- Emit demand sections
    let demSecRows := List.ofFn fun i : Fin k =>
      n :: (List.ofFn fun v : Fin n => [2] ++ NetData.signed (dem i v * (U : ℤ))).flatten
    have sI1 : Exec [] W (.setVar vI (.lit 0)) ⟨eE, hpD, [], pref1⟩ ⟨eE.set vI 0, hpD, [], pref1⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    have hW_dem : 2 * k * n + 2 * k + 2 * n + 10 < W := by
      have : 2 * k * n = 2 * (k * n) := by ring
      omega
    obtain ⟨eD1, kDE, hDE, hkDE, hpresDE⟩ := emitDemSections_exec (dem := dem) (U := U) (demF := demRows.flatten)
      (hp := hpD) (env := eE.set vI 0) (pref := pref1) hW_dem (Nat.mul_pos hMeff1 hDen1) (by omega) rfl
      (fun i v => by
        have hvle : (dem i v).natAbs ≤ inputMetric x := by
          have hr : (List.ofFn fun u : Fin n => [if dem i u < 0 then 1 else 0, (dem i u).natAbs]).flatten ∈ demRows :=
            List.mem_ofFn.mpr ⟨i, rfl⟩
          exact hdemVal _ hr _ (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨v, rfl⟩, by simp⟩)
        exact ⟨by omega, hmul3 _ hvle⟩)
      hhp2 (by simp [hE_K]) (by simp [hE_N]) (by simp [hE_U]) (by simp [hE_Dem]) (by simp)
    have hD1_K : eD1 vK = k := by rw [hpresDE vK (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hE_K]
    have hD1_M : eD1 vM = m := by rw [hpresDE vM (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hE_M]
    have hD1_U : eD1 vU = U := by rw [hpresDE vU (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hE_U]
    have hD1_St : eD1 vStA = 3 := by rw [hpresDE vStA (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hE_St]
    let pref2 := pref1 ++ demSecRows.flatten
    -- Emit start sections
    let startF : Fin k → Fin m → ℕ := fun i e => start i ⟨e, hE ▸ Set.mem_univ e⟩
    have hst_eq : startRows.flatten = (List.ofFn fun i : Fin k => List.ofFn (startF i)).flatten := by
      dsimp only [startRows]; congr 1; apply List.ofFn_inj.mpr; funext i
      rw [hsortE, List.map_map]
      apply List.ext_getElem (by simp); intro j _ _; simp [startF]
    let stSecRows := List.ofFn fun i : Fin k =>
      m :: (List.ofFn fun e : Fin m => [2, startF i e * U, 0]).flatten
    have sI2 : Exec [] W (.setVar vI (.lit 0)) ⟨eD1, hpD, [], pref2⟩ ⟨eD1.set vI 0, hpD, [], pref2⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    have hW_st : k * m + 2 * k + 2 * m + 10 < W := by omega
    obtain ⟨eEnd, kSE, hSE, hkSE⟩ := emitStartSections_exec (startF := startF) (U := U) (stF := startRows.flatten)
      (hp := hpD) (env := eD1.set vI 0) (pref := pref2) hW_st (by omega) hst_eq
      (fun i e => by
        have hstG := startFlat_getElem startF i.val i.isLt e.val e.isLt
        dsimp only at hstG
        have hmemC : startF i e ∈ startRows.flatten := by rw [hst_eq, ← hstG.2]; exact List.getElem_mem _
        rw [List.mem_flatten] at hmemC; obtain ⟨r, hr, hmem'⟩ := hmemC
        have hvle := hstVal r hr _ hmem'
        exact ⟨by omega, hmul3 _ hvle⟩)
      hhp3 (by simp [hD1_K]) (by simp [hD1_M]) (by simp [hD1_U]) (by simp [hD1_St]) (by simp)
    have hEmit : Exec [] W (emitCommValidStmt bits) ⟨envD, hpD, [], []⟩
        ⟨eEnd, hpD, [], pref2 ++ stSecRows.flatten⟩
        (4 + (1 + (kB + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
          (kE + (1 + (kDE + (1 + kSE)))))))))))))))))))))) :=
      .seq hScale (.seq hSetMV (.seq hBExec (.seq w1 (.seq w2 (.seq w3 (.seq w4 (.seq w5 (.seq w5'
        (.seq w6 (.seq w7 (.seq w8 (.seq w9 (.seq w10 (.seq w11 (.seq w12 (.seq w13 (.seq w14
          (.seq hEdge (.seq sI1 (.seq hDE (.seq sI2 hSE)))))))))))))))))))))
    have hsigSt : ∀ i e, NetData.signed ((startF i e * U : ℕ) : ℤ) = [startF i e * U, 0] := by
      intro i e; unfold NetData.signed
      simp only [Int.toNat_natCast, Int.neg_nonpos_iff, Int.natCast_nonneg, Int.toNat_of_nonpos]
    have hout : pref2 ++ stSecRows.flatten =
        Code.encode (Value := ℕ) (commBitsOf bits x, (commMetaOf x, commInnerInOf x)) := by
      change _ = [commBitsOf bits x] ++ (Code.encode (Value := ℕ) (commMetaOf x) ++ Code.encode (Value := ℕ) (commInnerInOf x))
      have hm1 : commMetaOf x = [1, k, m, maxV] := by unfold commMetaOf; rw [if_pos hval]
      rw [hm1, code_list_nat, code_list_nat]
      unfold commInnerInOf; rw [code_commSections_length, code_commSections, hd_eq]
      have hsecL : secLen = 9 + 4 * m + 2 * k + 3 * k * n + 3 * k * m := by dsimp only [secLen]; ring
      have hstSec : stSecRows = List.ofFn fun i : Fin k =>
          m :: (List.ofFn fun e : Fin m => [2] ++ NetData.signed ((startF i e * U : ℕ) : ℤ)).flatten := by
        dsimp only [stSecRows]; apply List.ofFn_inj.mpr; funext i; congr 2
        apply List.ofFn_inj.mpr; funext e; rw [hsigSt]; rfl
      rw [hstSec]
      dsimp only [pref2, pref1, pref0, prefM, demSecRows, tailFn, headFn, capFn, startF, mkCommData, rVal,
        U, epsInt, Meff, M, epsDen, epsNum]
      rw [hsecL]
      simp only [List.length_cons, List.length_nil, List.append_assoc, List.cons_append, List.nil_append]
    rw [hout] at hEmit
    have hkB_b : kB ≤ 24 * (if commBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 2 * bits.degree + 160 := by
      by_cases hbf : bits.factor = 0
      · rw [if_pos hbf] at hkB; omega
      · rw [if_neg hbf] at hkB
        have hsz_pos : 0 < sz := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _)
          (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _))) (by decide)
        have hlog_pos : 0 < logS ^ bits.degree := Nat.pow_pos (by dsimp only [logS]; omega)
        have hr_ne : commBitsOf bits x ≠ 0 := by rw [hr_eq]; exact Nat.mul_ne_zero (Nat.mul_ne_zero hbf hsz_pos.ne') hlog_pos.ne'
        rw [if_neg hr_ne]
        have hc1 : Nat.clog 2 (m + 2) ≤ 2 * TDMachine.logInputSize x + 10 :=
          clog_le_logInput_comm x (by
            have h1 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
              have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide)
              simpa only [pow_one] using this
            omega)
        have hc2 : Nat.clog 2 pExp ≤ 2 * TDMachine.logInputSize x + 10 := clog_le_logInput_comm x (by omega)
        have hc3 : Nat.clog 2 Rv ≤ 2 * TDMachine.logInputSize x + 10 := clog_le_logInput_comm x (by omega)
        dsimp only [pExp, Rv, Nv] at hc2 hc3
        omega
    have hkDE_b : k * (10 * n + 5) ≤ 5 * (k * (1 + 2 * n)) := by
      have e1 : 5 * (k * (1 + 2 * n)) = 10 * (k * n) + 5 * k := by ring
      have e2 : k * (10 * n + 5) = 10 * (k * n) + 5 * k := by ring
      omega
    have hkSE_b : k * (7 * m + 5) ≤ 7 * (k * (1 + eCard)) := by
      rw [heC]
      have e1 : 7 * (k * (1 + m)) = 7 * (k * m) + 7 * k := by ring
      have e2 : k * (7 * m + 5) = 7 * (k * m) + 5 * k := by ring
      omega
    refine ⟨_, _, .seq hParse (.seq hSetV (.seq hValExec (.ifTrue hcond1 (by decide) hEmit))), ?_, rfl, rfl⟩
    have hmul : (120 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if commBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) ≥
        120 * ((Code.encode (Value := ℕ) x).length +
          (if commBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) + 10 * bits.degree := by
      have h1 : 1 ≤ (Code.encode (Value := ℕ) x).length +
          (if commBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1 := by omega
      have h2 := Nat.mul_le_mul_left (10 * bits.degree) h1
      have hdist : (120 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
          (if commBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) =
          120 * ((Code.encode (Value := ℕ) x).length +
            (if commBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) +
          10 * bits.degree * ((Code.encode (Value := ℕ) x).length +
            (if commBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by ring
      omega
    have ha1 : 20 * k * (1 + 2 * n) = 20 * (k * (1 + 2 * n)) := by ring
    have ha2 : 18 * k * (1 + eCard) = 18 * (k * (1 + eCard)) := by ring
    clear * - hkP hkD hkB_b hkE hkDE hkSE hkDE_b hkSE_b hlen_x hmul heL heC ha1 ha2
    omega
  · have hcond0 : evalExpr W envD (.var vValid) = some 0 := by simp [evalExpr, hvD_eq, hval, show 0 < W by omega]
    have hinv : Exec [] W emitCommInvalidStmt ⟨envD, hpD, [], []⟩
        ⟨envD, hpD, [], [0, 4, 0, 0, 0, 0, 11, 4, 1, 5, 0, 0, 1, 1, 1, 0, 0, 0]⟩ 18 :=
      emitCommInvalidStmt_exec (by omega)
    have hout : [0, 4, 0, 0, 0, 0, 11, 4, 1, 5, 0, 0, 1, 1, 1, 0, 0, 0] =
        Code.encode (Value := ℕ) (commBitsOf bits x, (commMetaOf x, commInnerInOf x)) := by
      change _ = [commBitsOf bits x] ++ (Code.encode (Value := ℕ) (commMetaOf x) ++ Code.encode (Value := ℕ) (commInnerInOf x))
      have hb0 : commBitsOf bits x = 0 := by unfold commBitsOf; rw [if_neg hval]
      have hm0 : commMetaOf x = [0, 0, 0, 0] := by unfold commMetaOf; rw [if_neg hval]
      have hd0 : commDataOf x = KCommodityData.emptyData := by unfold commDataOf; rw [dif_neg hval]
      rw [hb0, hm0, code_list_nat, code_list_nat]
      unfold commInnerInOf; rw [hd0, code_commSections_length, code_commSections]
      simp [KCommodityData.emptyData]
    rw [hout] at hinv
    refine ⟨_, _, .seq hParse (.seq hSetV (.seq hValExec (.ifFalse hcond0 hinv))), ?_, rfl, rfl⟩
    have hmul : (120 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if commBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) ≥
        120 * ((Code.encode (Value := ℕ) x).length + 1) := Nat.mul_le_mul (by omega) (by omega)
    have ha1 : 20 * k * (1 + 2 * n) = 20 * (k * (1 + 2 * n)) := by ring
    have ha2 : 18 * k * (1 + eCard) = 18 * (k * (1 + eCard)) := by ring
    clear * - hkP hkD hlen_x hmul ha1 ha2
    omega

end Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PreComm
