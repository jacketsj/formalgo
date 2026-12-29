import MachineKit.MobileEntry
import MachineKit.VerifiedWord
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.WordSpec

/-!
# WP6 Core helper: linear-time IR loader for `Trial α r`

Reads the public input stream `Code.encode (PublicInput.encode t.input) ++ Code.encode xs`
where `PublicInput.encode t.input : List (List (List ℕ))` and `xs : List ℕ` into two exact
heap arrays `[rawCode.toArray, xs.toArray]`, installs a valid `Handles.View 2` for any
compiled `VerifiedRegion (List ℕ × List ℕ → Output)`, and publishes a `TDAlgorithm` on
`tdWordRAM operations` with linear loader overhead.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.CoreRawLoader

open Engine Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Control.Handles
open MachineKit.Control.Layout MachineKit.Portable
open Formalgo.Algorithms.BlockConvexFlow.Word

/-! ## 1. `WordCodeCompat` for `Trial α r` -/

theorem code_encode_trial {α : Type} [PublicInput α] {r : α → ℕ} {V : Type*} [Code ℕ V]
    (t : Trial α r) :
    Code.encode (Value := V) t = Code.encode (Value := V) (Trial.data t) := rfl

instance wordCodeCompat_trial {α : Type} [PublicInput α] {r : α → ℕ} :
    WordCodeCompat (Trial α r) :=
  letI : Nonempty (Trial α r) := ⟨⟨PublicInput.witness, fun _ => 0⟩⟩
  WordCodeCompat.ofInj (β := List (List (List ℕ)) × List ℕ) Trial.data Trial.data_injective

private theorem tmp_ne_reg (k i : ℕ) : tmp k ≠ reg i := by change 4 * k + 2 ≠ 4 * i; omega
private theorem reg_ne_tmp (i k : ℕ) : reg i ≠ tmp k := by change 4 * i ≠ 4 * k + 2; omega

@[simp] private theorem env_set_tmp_ne {e : Env} {a b v : ℕ} (h : a ≠ b) :
    (e.set (tmp a) v) (tmp b) = e (tmp b) :=
  Env.set_ne _ _ (by unfold tmp; omega)

@[simp] private theorem env_set_tmp_reg {e : Env} {a i v : ℕ} :
    (e.set (tmp a) v) (reg i) = e (reg i) :=
  Env.set_ne _ _ (reg_ne_tmp i a)

@[simp] private theorem env_set_tmp_self {e : Env} {a v : ℕ} :
    (e.set (tmp a) v) (tmp a) = v :=
  Env.set_self _ _ _

/-! ## 2. Exact flat encoding of `List (List (List ℕ))` -/

theorem code_list_nat (xs : List ℕ) :
    Code.encode (Value := ℕ) xs = xs.length :: xs := by
  change [xs.length] ++ xs.flatMap (fun n => [n]) = _
  simp

theorem code_table_nat (rows : List (List ℕ)) :
    Code.encode (Value := ℕ) rows =
      rows.length :: rows.flatMap (fun r => r.length :: r) := by
  change [rows.length] ++ rows.flatMap (fun r => Code.encode (Value := ℕ) r) = _
  simp [code_list_nat]

theorem code_sections_nat (secs : List (List (List ℕ))) :
    Code.encode (Value := ℕ) secs =
      secs.length :: secs.flatMap (fun t => t.length :: t.flatMap (fun r => r.length :: r)) := by
  change [secs.length] ++ secs.flatMap (fun t => Code.encode (Value := ℕ) t) = _
  simp [code_table_nat]

/-! ## 3. Doubling-buffer IR prelude using exclusively `tmp k = 4*k + 2` variables -/

-- All prelude variables lie in `{4 * k + 2 | k < 15}`, disjoint from `reg i = 4 * i`,
-- `ptr i = 4 * i + 1`, and `gap = 3`.
private abbrev vBuf     : Var := tmp 0
private abbrev vLen     : Var := tmp 1
private abbrev vCap     : Var := tmp 2
private abbrev vNewCap  : Var := tmp 3
private abbrev vNewBuf  : Var := tmp 4
private abbrev vCopyIdx : Var := tmp 5
private abbrev vCopyVal : Var := tmp 6
private abbrev vVal     : Var := tmp 7
private abbrev vS       : Var := tmp 8
private abbrev vSi      : Var := tmp 9
private abbrev vT       : Var := tmp 10
private abbrev vTi      : Var := tmp 11
private abbrev vR       : Var := tmp 12
private abbrev vRi      : Var := tmp 13
private abbrev vArr1    : Var := tmp 14
private abbrev vXsLen   : Var := tmp 15
private abbrev vArr2    : Var := tmp 16
private abbrev vBi      : Var := tmp 17

private def copyLoop (src dst lenV idxV tmpV : Var) : Stmt :=
  .whileLoop (.bin .less (.var idxV) (.var lenV))
    (.seq (.load tmpV (.var src) (.var idxV))
      (.seq (.store (.var dst) (.var idxV) (.var tmpV))
        (.setVar idxV (.bin .add (.var idxV) (.lit 1)))))

private def growStmt : Stmt :=
  .seq (.setVar vNewCap (.bin .add (.var vCap) (.var vCap)))
    (.seq (.alloc vNewBuf (.var vNewCap) (.lit 0))
      (.seq (.setVar vCopyIdx (.lit 0))
        (.seq (copyLoop vBuf vNewBuf vLen vCopyIdx vCopyVal)
          (.seq (.setVar vBuf (.var vNewBuf))
            (.setVar vCap (.var vNewCap))))))

private def pushStmt (valV : Var) : Stmt :=
  .seq (.ifThenElse (.bin .less (.var vLen) (.var vCap)) .skip growStmt)
    (.seq (.store (.var vBuf) (.var vLen) (.var valV))
      (.setVar vLen (.bin .add (.var vLen) (.lit 1))))

private def readPush (dstV : Var) : Stmt :=
  .seq (.readIn dstV) (pushStmt dstV)

private def rowLoop : Stmt :=
  .whileLoop (.bin .less (.var vRi) (.var vR))
    (.seq (readPush vVal)
      (.setVar vRi (.bin .add (.var vRi) (.lit 1))))

private def tableLoop : Stmt :=
  .whileLoop (.bin .less (.var vTi) (.var vT))
    (.seq (readPush vR)
      (.seq (.setVar vRi (.lit 0))
        (.seq rowLoop
          (.setVar vTi (.bin .add (.var vTi) (.lit 1))))))

private def secLoop : Stmt :=
  .whileLoop (.bin .less (.var vSi) (.var vS))
    (.seq (readPush vT)
      (.seq (.setVar vTi (.lit 0))
        (.seq tableLoop
          (.setVar vSi (.bin .add (.var vSi) (.lit 1))))))

private def shrinkStmt : Stmt :=
  .seq (.alloc vArr1 (.var vLen) (.lit 0))
    (.seq (.setVar vCopyIdx (.lit 0))
      (copyLoop vBuf vArr1 vLen vCopyIdx vCopyVal))

private def readBitsStmt : Stmt :=
  .seq (.readIn vXsLen)
    (.seq (.alloc vArr2 (.var vXsLen) (.lit 0))
      (.seq (.setVar vBi (.lit 0))
        (.whileLoop (.bin .less (.var vBi) (.var vXsLen))
          (.seq (.readIn vVal)
            (.seq (.store (.var vArr2) (.var vBi) (.var vVal))
              (.setVar vBi (.bin .add (.var vBi) (.lit 1))))))))

private def handoffStmt : Stmt :=
  .seq (.setVar (reg 0) (.var vLen))
    (.seq (.setVar (reg 1) (.var vXsLen))
      (.seq (.setVar (ptr 0) (.var vArr1))
        (.seq (.setVar (ptr 1) (.var vArr2))
          (.setVar gap (.var vArr1)))))

/-- Complete IR prelude reading `(secs : List (List (List ℕ)), xs : List ℕ)` from `inStream`
and establishing `Handles.View 2` for `(Code.encode secs, xs)`. -/
def loadSectionsAndBits : Stmt :=
  .seq (.setVar vCap (.lit 1))
    (.seq (.alloc vBuf (.var vCap) (.lit 0))
      (.seq (.setVar vLen (.lit 0))
        (.seq (readPush vS)
          (.seq (.setVar vSi (.lit 0))
            (.seq secLoop
              (.seq shrinkStmt
                (.seq readBitsStmt handoffStmt)))))))

theorem loadSectionsAndBits_wf : loadSectionsAndBits.wfCalls [] := by
  simp [loadSectionsAndBits, readPush, pushStmt, growStmt, copyLoop,
    secLoop, tableLoop, rowLoop, shrinkStmt, readBitsStmt, handoffStmt, Stmt.wfCalls]

/-! ## 4. Invariant and exact execution of the doubling buffer -/

/-- State invariant of the dynamic buffer `(buf, len, cap)` holding `acc : List ℕ`. -/
private structure BufInv (W : ℕ) (acc : List ℕ) (st : State) : Prop where
  cap_pos : 0 < st.env vCap
  len_eq : st.env vLen = acc.length
  len_le : acc.length ≤ st.env vCap
  cap_le : st.env vCap ≤ 2 * (acc.length + 1)
  buf_lt : st.env vBuf < st.heap.length
  buf_eq : st.heap[st.env vBuf]? =
    some (acc ++ List.replicate (st.env vCap - acc.length) 0).toArray
  vals_lt : ∀ v ∈ acc, v < W
  no_regs : ∀ i, st.env (reg i) = 0

private theorem copyLoop_exec {W : ℕ} {src dst lenV idxV tmpV : Var}
    (hsrc_idx : src ≠ idxV) (hsrc_tmp : src ≠ tmpV)
    (hdst_idx : dst ≠ idxV) (hdst_tmp : dst ≠ tmpV)
    (hlen_idx : lenV ≠ idxV) (hlen_tmp : lenV ≠ tmpV)
    (hidx_tmp : idxV ≠ tmpV)
    (htmp_src : ∀ i, tmpV ≠ reg i) (hidx_reg : ∀ i, idxV ≠ reg i)
    (hw : 1 < W)
    (acc : List ℕ) (extra : ℕ)
    (hacc_lt : ∀ v ∈ acc, v < W) (hlen_W : acc.length < W)
    (st : State) (sIdx dIdx : ℕ)
    (hs : st.env src = sIdx) (hd : st.env dst = dIdx)
    (hl : st.env lenV = acc.length)
    (hsrc_W : sIdx < W) (hdst_W : dIdx < W)
    (hs_ne_hd : sIdx ≠ dIdx)
    (hs_arr : ∃ sExtra, st.heap[sIdx]? = some (acc ++ List.replicate sExtra 0).toArray)
    (hd_arr : st.heap[dIdx]? = some (List.replicate (acc.length + extra) 0).toArray)
    (hidx0 : st.env idxV = 0) :
    ∃ out, Exec [] W (copyLoop src dst lenV idxV tmpV) st out (4 * acc.length + 1) ∧
      out.inStream = st.inStream ∧
      out.outStream = st.outStream ∧
      out.heap = st.heap.set dIdx (acc ++ List.replicate extra 0).toArray ∧
      (∀ v, v ≠ idxV → v ≠ tmpV → out.env v = st.env v) := by
  obtain ⟨sExtra, hs_arr⟩ := hs_arr
  suffices ∀ (k : ℕ) (hk : k ≤ acc.length) (st' : State),
      st'.env src = sIdx → st'.env dst = dIdx → st'.env lenV = acc.length →
      st'.env idxV = k →
      st'.heap = st.heap.set dIdx
        ((acc.take k ++ List.replicate (acc.length - k + extra) 0).toArray) →
      st'.inStream = st.inStream → st'.outStream = st.outStream →
      ∃ out, Exec [] W (copyLoop src dst lenV idxV tmpV) st' out (4 * (acc.length - k) + 1) ∧
        out.inStream = st.inStream ∧ out.outStream = st.outStream ∧
        out.heap = st.heap.set dIdx (acc ++ List.replicate extra 0).toArray ∧
        (∀ v, v ≠ idxV → v ≠ tmpV → out.env v = st'.env v) by
    have h0 := this 0 (Nat.zero_le _) st hs hd hl hidx0 ?_ rfl rfl
    · simpa using h0
    · have hdl : dIdx < st.heap.length := (List.getElem?_eq_some_iff.mp hd_arr).1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        by_cases hdi : dIdx = i
        · subst hdi
          simp only [List.getElem_set_self, List.take_zero, List.nil_append, Nat.sub_zero]
          have hget := List.getElem?_eq_some_iff.mp hd_arr
          exact hget.2
        · rw [List.getElem_set_ne hdi]
  intro k hk
  induction hrem : acc.length - k generalizing k with
  | zero =>
    intro st' hs' hd' hl' hk' hh' hin' hout'
    have hkeq : k = acc.length := by omega
    subst hkeq
    refine ⟨st', ?_, hin', hout', ?_, fun _ _ _ => rfl⟩
    · apply Exec.whileFalse
      simp [evalExpr, evalBinOp, hk', hl', hlen_W, hw]
    · simpa [List.take_length] using hh'
  | succ rem ih =>
    intro st' hs' hd' hl' hk' hh' hin' hout'
    have hk_lt : k < acc.length := by omega
    have hdl : dIdx < st.heap.length := (List.getElem?_eq_some_iff.mp hd_arr).1
    have hsl : sIdx < st.heap.length := (List.getElem?_eq_some_iff.mp hs_arr).1
    have hs_in : st'.heap[sIdx]? = some (acc ++ List.replicate sExtra 0).toArray := by
      rw [hh', List.getElem?_set_ne hs_ne_hd.symm]
      exact hs_arr
    have hd_in : st'.heap[dIdx]? =
        some (acc.take k ++ List.replicate (acc.length - k + extra) 0).toArray := by
      rw [hh', List.getElem?_set_self hdl]
      simp [show rem + 1 = acc.length - k by omega]
    set aSrc := (acc ++ List.replicate sExtra 0).toArray
    set aDst := (acc.take k ++ List.replicate (acc.length - k + extra) 0).toArray
    have hk_src : k < aSrc.size := by simp [aSrc]; omega
    have hk_dst : k < aDst.size := by simp [aDst, List.length_take, min_eq_left hk_lt.le]; omega
    have ha_val : aSrc[k] = acc[k] := by simp [aSrc, List.getElem_append_left hk_lt]
    have hval_W : acc[k] < W := hacc_lt _ (List.getElem_mem hk_lt)
    have hk_W : k < W := hk_lt.trans hlen_W
    have hk1_W : k + 1 < W := by omega
    let st1 := { st' with env := st'.env.set tmpV acc[k] }
    let st2 := { st1 with heap := st'.heap.set dIdx (aDst.set k acc[k] hk_dst) }
    let st3 := { st2 with env := st2.env.set idxV (k + 1) }
    have hload : Exec [] W (.load tmpV (.var src) (.var idxV)) st' st1 1 := by
      have h := Exec.load (procs := []) (W := W) (dst := tmpV)
        (blkE := .var src) (idxE := .var idxV) (b := sIdx) (idx := k) (a := aSrc) st'
        (by simp [evalExpr, hs', hsrc_W]) (by simp [evalExpr, hk', hk_W]) hs_in hk_src
        (by rw [ha_val]; exact hval_W)
      simpa [st1, ha_val] using h
    have hstore : Exec [] W (.store (.var dst) (.var idxV) (.var tmpV)) st1 st2 1 := by
      exact Exec.store (b := dIdx) (idx := k) (v := acc[k]) (a := aDst) st1
        (by simp [evalExpr, st1, Env.set_ne _ _ hdst_tmp, hd', hdst_W])
        (by simp [evalExpr, st1, Env.set_ne _ _ hidx_tmp, hk', hk_W])
        (by simp [evalExpr, st1, hval_W]) hd_in hk_dst
    have hinc : Exec [] W (.setVar idxV (.bin .add (.var idxV) (.lit 1))) st2 st3 1 := by
      apply Exec.setVar
      simp [evalExpr, evalBinOp, st2, st1, Env.set_ne _ _ hidx_tmp, hk', hk_W, hw, hk1_W]
    have hdst_eq : aDst.set k acc[k] hk_dst =
        (acc.take (k + 1) ++ List.replicate (acc.length - (k + 1) + extra) 0).toArray := by
      have h2 : acc.take (k + 1) = acc.take k ++ [acc[k]] := List.take_succ_eq_append_getElem hk_lt
      have hlen_t : (acc.take k).length = k := List.length_take_of_le hk_lt.le
      have hlen_t1 : (acc.take (k + 1)).length = k + 1 := List.length_take_of_le hk_lt
      apply Array.ext
      · simp [aDst, hlen_t, hlen_t1]; omega
      · intro i hi1 hi2
        by_cases hik : i = k
        · subst i
          rw [Array.getElem_set_self, List.getElem_toArray,
            List.getElem_append_left (by omega : k < (acc.take (k + 1)).length)]
          simp [List.getElem_take]
        · rw [Array.getElem_set_ne (pj := by simpa [Array.size_set] using hi1) (h := by omega)]
          dsimp only [aDst]
          rw [List.getElem_toArray, List.getElem_toArray]
          by_cases hilt : i < k
          · rw [List.getElem_append_left (by omega : i < (acc.take k).length),
              List.getElem_append_left (by omega : i < (acc.take (k + 1)).length)]
            simp [List.getElem_take]
          · rw [List.getElem_append_right (by omega : (acc.take k).length ≤ i),
              List.getElem_append_right (by omega : (acc.take (k + 1)).length ≤ i)]
            simp
    have hh3 : st3.heap = st.heap.set dIdx
        (acc.take (k + 1) ++ List.replicate (acc.length - (k + 1) + extra) 0).toArray := by
      simp [st3, st2, hh', List.set_set, hdst_eq]
    obtain ⟨out, hloop, hin_o, hout_o, hh_o, henv_o⟩ := ih (k + 1) (by omega) (by omega) st3
      (by simp [st3, st2, st1, Env.set_ne _ _ hsrc_idx, Env.set_ne _ _ hsrc_tmp, hs'])
      (by simp [st3, st2, st1, Env.set_ne _ _ hdst_idx, Env.set_ne _ _ hdst_tmp, hd'])
      (by simp [st3, st2, st1, Env.set_ne _ _ hlen_idx, Env.set_ne _ _ hlen_tmp, hl'])
      (by simp [st3])
      (by simpa [show acc.length - (k + 1) = rem by omega] using hh3) hin' hout'
    have hguard : evalExpr W st'.env (.bin .less (.var idxV) (.var lenV)) = some 1 := by
      simp [evalExpr, evalBinOp, hk', hl', hk_W, hlen_W, hw, hk_lt]
    refine ⟨out, ?_, hin_o, hout_o, hh_o, fun v hv1 hv2 => ?_⟩
    · have hrun := Exec.whileTrue hguard (by decide) (Exec.seq hload (Exec.seq hstore hinc)) hloop
      have hsteps : 1 + (1 + (1 + 1)) + (4 * rem + 1) = 4 * (rem + 1) + 1 := by omega
      change Exec [] W (copyLoop src dst lenV idxV tmpV) st' out (4 * (rem + 1) + 1)
      rwa [← hsteps]
    · rw [henv_o v hv1 hv2]
      simp [st3, st2, st1, Env.set_ne _ _ hv1, Env.set_ne _ _ hv2]

private theorem push_exec {W : ℕ} (valV : Var)
    (hval_ne : valV ∉ [vBuf, vLen, vCap, vNewCap, vNewBuf, vCopyIdx, vCopyVal])
    (hval_reg : ∀ i, valV ≠ reg i)
    (hw : 1 < W) (acc : List ℕ) (v : ℕ) (st : State)
    (hinv : BufInv W acc st) (hval : st.env valV = v) (hvW : v < W)
    (hcap_W : 2 * st.env vCap < W) (hheap_W : st.heap.length < W) :
    ∃ out k, Exec [] W (pushStmt valV) st out k ∧
      BufInv W (acc ++ [v]) out ∧
      out.inStream = st.inStream ∧ out.outStream = st.outStream ∧
      (out.heap.length = st.heap.length ∨ out.heap.length = st.heap.length + 1) ∧
      (∀ u, u ∉ [vBuf, vLen, vCap, vNewCap, vNewBuf, vCopyIdx, vCopyVal] →
        out.env u = st.env u) ∧
      (k + 8 * st.env vCap ≤ 8 * out.env vCap + 20) := by
  have hlen_W : acc.length < W := by have := hinv.len_le; omega
  have hlen1_W : acc.length + 1 < W := by have := hinv.len_le; omega
  have hcap1_W : st.env vCap < W := by omega
  have hbuf_W : st.env vBuf < W := hinv.buf_lt.trans hheap_W
  -- First execute the optional grow step, producing `stG` with `acc.length < stG.env vCap`
  have hgrow : ∃ stG kg,
      Exec [] W (.ifThenElse (.bin .less (.var vLen) (.var vCap)) .skip growStmt) st stG kg ∧
      BufInv W acc stG ∧
      acc.length < stG.env vCap ∧
      stG.env vCap ≤ 2 * st.env vCap ∧
      stG.inStream = st.inStream ∧ stG.outStream = st.outStream ∧
      (stG.heap.length = st.heap.length ∨ stG.heap.length = st.heap.length + 1) ∧
      (∀ u, u ∉ [vBuf, vCap, vNewCap, vNewBuf, vCopyIdx, vCopyVal] → stG.env u = st.env u) ∧
      kg + 8 * st.env vCap ≤ 8 * stG.env vCap + 10 := by
    by_cases hlt : acc.length < st.env vCap
    · refine ⟨st, 2, ?_, hinv, hlt, by omega, rfl, rfl, Or.inl rfl, fun _ _ => rfl, by omega⟩
      exact Exec.ifTrue (v := 1)
        (by simp [evalExpr, evalBinOp, hinv.len_eq, hlen_W, hcap1_W, hw, hlt])
        (by decide) (Exec.skip st)
    · have heq : acc.length = st.env vCap := by have := hinv.len_le; omega
      have h2cap_W : 2 * st.env vCap < W := hcap_W
      let st1 := { st with env := st.env.set vNewCap (2 * st.env vCap) }
      let st2 := { st1 with
        env := st1.env.set vNewBuf st.heap.length
        heap := st.heap ++ [Array.replicate (2 * st.env vCap) 0] }
      let st3 := { st2 with env := st2.env.set vCopyIdx 0 }
      have hs1 : Exec [] W (.setVar vNewCap (.bin .add (.var vCap) (.var vCap))) st st1 1 := by
        apply Exec.setVar
        simp [evalExpr, evalBinOp, hcap1_W, hw, show st.env vCap + st.env vCap = 2 * st.env vCap by omega, h2cap_W]
      have hs2 : Exec [] W (.alloc vNewBuf (.var vNewCap) (.lit 0)) st1 st2 (2 * st.env vCap + 1) := by
        apply Exec.alloc
        · simp [evalExpr, st1, h2cap_W]
        · simp [evalExpr, show 0 < W by omega]
        · exact hheap_W
      have hs3 : Exec [] W (.setVar vCopyIdx (.lit 0)) st2 st3 1 :=
        Exec.setVar st2 (by simp [evalExpr, show 0 < W by omega])
      have hsrc_in : st3.heap[st.env vBuf]? = some (acc ++ List.replicate 0 0).toArray := by
        have h1 := hinv.buf_eq
        rw [heq, Nat.sub_self] at h1
        simpa [st3, st2, List.getElem?_append_left hinv.buf_lt] using h1
      have hdst_in : st3.heap[st.heap.length]? =
          some (List.replicate (acc.length + st.env vCap) 0).toArray := by
        simp [st3, st2, show acc.length + st.env vCap = 2 * st.env vCap by omega]
      obtain ⟨st4, hcp, hin4, hout4, hh4, henv4⟩ :=
        copyLoop_exec (src := vBuf) (dst := vNewBuf) (lenV := vLen) (idxV := vCopyIdx)
          (tmpV := vCopyVal) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (tmp_ne_reg 6) (tmp_ne_reg 5)
          hw acc (st.env vCap) hinv.vals_lt hlen_W st3 (st.env vBuf) st.heap.length
          (by simp [st3, st2, st1, vBuf, vNewCap, vNewBuf, vCopyIdx])
          (by simp [st3, st2, vNewBuf, vCopyIdx])
          (by simp [st3, st2, st1, vLen, vNewCap, vNewBuf, vCopyIdx, hinv.len_eq])
          hbuf_W hheap_W (Nat.ne_of_lt hinv.buf_lt)
          ⟨0, hsrc_in⟩ hdst_in (by simp [st3])
      let st5 := { st4 with env := st4.env.set vBuf st.heap.length }
      let st6 := { st5 with env := st5.env.set vCap (2 * st.env vCap) }
      have hs5 : Exec [] W (.setVar vBuf (.var vNewBuf)) st4 st5 1 := by
        apply Exec.setVar
        rw [evalExpr, henv4 vNewBuf (by decide) (by decide)]
        simp [st3, st2, vNewBuf, vCopyIdx, hheap_W]
      have hs6 : Exec [] W (.setVar vCap (.var vNewCap)) st5 st6 1 := by
        apply Exec.setVar
        rw [evalExpr, show st5.env vNewCap = st4.env vNewCap by simp [st5, vNewCap, vBuf]]
        rw [henv4 vNewCap (by decide) (by decide)]
        simp [st3, st2, st1, vNewCap, vNewBuf, vCopyIdx, h2cap_W]
      have hguardF : evalExpr W st.env (.bin .less (.var vLen) (.var vCap)) = some 0 := by
        simp [evalExpr, evalBinOp, hinv.len_eq, heq, hcap1_W, hw]
      have hgrow_exec := Exec.ifFalse (t := .skip) hguardF
        (Exec.seq hs1 (Exec.seq hs2 (Exec.seq hs3 (Exec.seq hcp (Exec.seq hs5 hs6)))))
      have hh6_eq : st6.heap = st.heap ++ [(acc ++ List.replicate (st.env vCap) 0).toArray] := by
        simp [st6, st5, hh4, st3, st2, List.set_append_right]
      have hlen6 : st6.env vLen = acc.length := by
        have h1 : st6.env vLen = st4.env vLen := by simp [st6, st5, vLen, vBuf, vCap]
        rw [h1, henv4 vLen (by decide) (by decide)]
        simp [st3, st2, st1, vLen, vNewCap, vNewBuf, vCopyIdx, hinv.len_eq]
      have hbuf6 : st6.env vBuf = st.heap.length := by simp [st6, st5, vBuf, vCap]
      have hcap6 : st6.env vCap = 2 * st.env vCap := by simp [st6]
      refine ⟨st6, _, hgrow_exec, ?_, by rw [hcap6]; have := hinv.cap_pos; omega,
        by rw [hcap6], hin4, hout4, Or.inr (by simp [hh6_eq]), ?_, ?_⟩
      · refine ⟨by rw [hcap6]; have := hinv.cap_pos; omega, hlen6,
          by rw [hcap6]; omega, by rw [hcap6]; omega, by rw [hbuf6, hh6_eq]; simp, ?_, hinv.vals_lt,
          fun i => ?_⟩
        · rw [hbuf6, hcap6, hh6_eq, List.getElem?_append_right le_rfl, Nat.sub_self]
          simp [show 2 * st.env vCap - acc.length = st.env vCap by omega]
        · have hne : ∀ k, reg i ≠ tmp k := reg_ne_tmp i
          simp only [st6, st5, Env.set_ne _ _ (hne 2), Env.set_ne _ _ (hne 0)]
          rw [henv4 (reg i) (hne 5) (hne 6)]
          simp only [st3, st2, st1, Env.set_ne _ _ (hne 5), Env.set_ne _ _ (hne 4),
            Env.set_ne _ _ (hne 3)]
          exact hinv.no_regs i
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
        simp only [st6, st5, Env.set_ne _ _ h2, Env.set_ne _ _ h1]
        rw [henv4 u h5 h6]
        simp only [st3, st2, st1, Env.set_ne _ _ h5, Env.set_ne _ _ h4, Env.set_ne _ _ h3]
      · rw [hcap6]; omega
  obtain ⟨stG, kg, hgr_ex, hinvG, hltG, hcapG_le, hinG, houtG, hhG, henvG, hkg⟩ := hgrow
  have hvalG : stG.env valV = v := by
    rw [henvG valV (by simp_all [List.mem_cons])]
    exact hval
  have hbufG_W : stG.env vBuf < W := by
    have := hinvG.buf_lt
    rcases hhG with h | h <;> omega
  set aG := (acc ++ List.replicate (stG.env vCap - acc.length) 0).toArray
  have hlen_lt_aG : acc.length < aG.size := by simp [aG]; omega
  let stS := { stG with heap := stG.heap.set (stG.env vBuf) (aG.set acc.length v hlen_lt_aG) }
  let stF := { stS with env := stS.env.set vLen (acc.length + 1) }
  have hstore : Exec [] W (.store (.var vBuf) (.var vLen) (.var valV)) stG stS 1 :=
    Exec.store (b := stG.env vBuf) (idx := acc.length) (v := v) (a := aG) stG
      (by simp [evalExpr, hbufG_W]) (by simp [evalExpr, hinvG.len_eq, hlen_W])
      (by simp [evalExpr, hvalG, hvW]) hinvG.buf_eq hlen_lt_aG
  have hinc : Exec [] W (.setVar vLen (.bin .add (.var vLen) (.lit 1))) stS stF 1 := by
    apply Exec.setVar
    simp [evalExpr, evalBinOp, stS, hinvG.len_eq, hlen_W, hw, hlen1_W]
  have hset_eq : aG.set acc.length v hlen_lt_aG =
      ((acc ++ [v]) ++ List.replicate (stG.env vCap - (acc.length + 1)) 0).toArray := by
    apply Array.ext
    · simp [aG]; omega
    · intro i hi1 hi2
      by_cases hik : i = acc.length
      · subst i
        rw [Array.getElem_set_self, List.getElem_toArray,
          List.getElem_append_left (by simp : acc.length < (acc ++ [v]).length)]
        simp
      · rw [Array.getElem_set_ne (pj := by simpa [Array.size_set] using hi1) (h := by omega)]
        dsimp only [aG]
        rw [List.getElem_toArray, List.getElem_toArray]
        by_cases hilt : i < acc.length
        · rw [List.getElem_append_left hilt,
            List.getElem_append_left (by simp; omega : i < (acc ++ [v]).length),
            List.getElem_append_left hilt]
        · rw [List.getElem_append_right (by omega : acc.length ≤ i),
            List.getElem_append_right (by simp; omega : (acc ++ [v]).length ≤ i)]
          simp
  refine ⟨stF, kg + (1 + 1), Exec.seq hgr_ex (Exec.seq hstore hinc), ?_, hinG, houtG,
    by simpa [stF, stS] using hhG, ?_, ?_⟩
  · refine ⟨by simp [stF, stS, vCap, vLen, hinvG.cap_pos],
      by simp [stF], by simp [stF, stS, vCap, vLen]; omega,
      by
        have hcapEq : stF.env vCap = stG.env vCap := by simp [stF, stS, vCap, vLen]
        have hcle := hinvG.cap_le
        rw [hcapEq, List.length_append, List.length_singleton]
        omega,
      by simp [stF, stS, vBuf, vLen, hinvG.buf_lt], ?_, ?_, ?_⟩
    · simp only [stF, stS, Env.set_ne _ _ (by decide : vBuf ≠ vLen),
        Env.set_ne _ _ (by decide : vCap ≠ vLen), List.getElem?_set_self hinvG.buf_lt,
        List.length_append, List.length_singleton, hset_eq]
    · intro w hw'
      rcases List.mem_append.mp hw' with hw1 | hw2
      · exact hinvG.vals_lt w hw1
      · rw [List.mem_singleton.mp hw2]; exact hvW
    · intro i
      simp only [stF, stS, Env.set_ne _ _ (reg_ne_tmp i 1)]
      exact hinvG.no_regs i
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hu
    simp only [stF, stS, Env.set_ne _ _ h2]
    exact henvG u (by simp [h1, h3, h4, h5, h6, h7])
  · have hcapF : stF.env vCap = stG.env vCap := by simp [stF, stS, vCap, vLen]
    rw [hcapF]; omega

private theorem BufInv.set_other {W : ℕ} {acc : List ℕ} {st : State} (h : BufInv W acc st)
    (v : Var) (val : ℕ) (hv_buf : v ≠ vBuf) (hv_len : v ≠ vLen) (hv_cap : v ≠ vCap)
    (hv_reg : ∀ i, reg i ≠ v) :
    BufInv W acc { st with env := st.env.set v val } :=
  { cap_pos := by dsimp only; rw [Env.set_ne _ _ hv_cap.symm]; exact h.cap_pos
    len_eq := by dsimp only; rw [Env.set_ne _ _ hv_len.symm]; exact h.len_eq
    len_le := by dsimp only; rw [Env.set_ne _ _ hv_cap.symm]; exact h.len_le
    cap_le := by dsimp only; rw [Env.set_ne _ _ hv_cap.symm]; exact h.cap_le
    buf_lt := by dsimp only; rw [Env.set_ne _ _ hv_buf.symm]; exact h.buf_lt
    buf_eq := by dsimp only; rw [Env.set_ne _ _ hv_buf.symm, Env.set_ne _ _ hv_cap.symm]; exact h.buf_eq
    vals_lt := h.vals_lt
    no_regs := fun i => by dsimp only; rw [Env.set_ne _ _ (hv_reg i)]; exact h.no_regs i }

private theorem readPush_exec {W : ℕ} (dstV : Var)
    (hdst_ne : dstV ∉ [vBuf, vLen, vCap, vNewCap, vNewBuf, vCopyIdx, vCopyVal])
    (hdst_reg : ∀ i, dstV ≠ reg i)
    (hw : 1 < W) (acc : List ℕ) (v : ℕ) (rest : List ℕ) (st : State)
    (hinv : BufInv W acc st) (hin : st.inStream = v :: rest) (hvW : v < W)
    (hcap_W : 2 * st.env vCap < W) (hheap_W : st.heap.length < W) :
    ∃ out k, Exec [] W (readPush dstV) st out k ∧
      BufInv W (acc ++ [v]) out ∧
      out.env dstV = v ∧
      out.inStream = rest ∧ out.outStream = st.outStream ∧
      (out.heap.length = st.heap.length ∨ out.heap.length = st.heap.length + 1) ∧
      (∀ u, u ≠ dstV → u ∉ [vBuf, vLen, vCap, vNewCap, vNewBuf, vCopyIdx, vCopyVal] →
        out.env u = st.env u) ∧
      (k + 8 * st.env vCap ≤ 8 * out.env vCap + 21) := by
  let stR := { st with env := st.env.set dstV v, inStream := rest }
  have hread : Exec [] W (.readIn dstV) st stR 1 := Exec.readIn st hin hvW
  have hne : ∀ u ∈ [vBuf, vLen, vCap, vNewCap, vNewBuf, vCopyIdx, vCopyVal], u ≠ dstV :=
    fun u hu heq => hdst_ne (heq ▸ hu)
  have hinvR : BufInv W acc stR :=
    { cap_pos := by simp [stR, Env.set_ne _ _ (hne vCap (by simp)), hinv.cap_pos]
      len_eq := by simp [stR, Env.set_ne _ _ (hne vLen (by simp)), hinv.len_eq]
      len_le := by simp [stR, Env.set_ne _ _ (hne vCap (by simp)), hinv.len_le]
      cap_le := by simp [stR, Env.set_ne _ _ (hne vCap (by simp)), hinv.cap_le]
      buf_lt := by simp [stR, Env.set_ne _ _ (hne vBuf (by simp)), hinv.buf_lt]
      buf_eq := by
        simp [stR, Env.set_ne _ _ (hne vBuf (by simp)), Env.set_ne _ _ (hne vCap (by simp)),
          hinv.buf_eq]
      vals_lt := hinv.vals_lt
      no_regs := fun i => by simp [stR, Env.set_ne _ _ (hdst_reg i).symm, hinv.no_regs i] }
  have hcapR : stR.env vCap = st.env vCap := by simp [stR, Env.set_ne _ _ (hne vCap (by simp))]
  obtain ⟨out, k, hp, hinvO, hinO, houtO, hhO, henvO, hkO⟩ :=
    push_exec dstV hdst_ne hdst_reg hw acc v stR hinvR (by simp [stR]) hvW
      (by rw [hcapR]; exact hcap_W) hheap_W
  refine ⟨out, 1 + k, Exec.seq hread hp, hinvO, ?_, hinO, houtO, hhO, fun u hu1 hu2 => ?_, ?_⟩
  · rw [henvO dstV hdst_ne]; simp [stR]
  · rw [henvO u hu2]; simp [stR, Env.set_ne _ _ hu1]
  · rw [hcapR] at hkO; omega

/-! ## 5. Amortized reading of rows, tables, and sections -/

/-- Exact execution of `rowLoop` on `r : List ℕ`: reads `r` and pushes all entries onto `acc`. -/
private theorem rowLoop_exec {W : ℕ} (hw : 1 < W) (r rest : List ℕ) (acc : List ℕ) (st : State)
    (hinv : BufInv W acc st) (hR : st.env vR = r.length) (hRi : st.env vRi = 0)
    (hin : st.inStream = r ++ rest) (hvals : ∀ v ∈ r, v < W)
    (hcap_bound : 4 * (acc.length + r.length + 1) < W)
    (hheap_bound : st.heap.length + r.length < W) :
    ∃ out k, Exec [] W rowLoop st out k ∧
      BufInv W (acc ++ r) out ∧
      out.inStream = rest ∧ out.outStream = st.outStream ∧
      out.heap.length ≤ st.heap.length + r.length ∧
      (∀ u, u ∉ [vBuf, vLen, vCap, vNewCap, vNewBuf, vCopyIdx, vCopyVal, vVal, vRi] →
        out.env u = st.env u) ∧
      (k + 8 * st.env vCap ≤ 8 * out.env vCap + 25 * r.length + 1) := by
  suffices ∀ (done todo : List ℕ) (st' : State),
      BufInv W (acc ++ done) st' →
      st'.env vR = done.length + todo.length →
      st'.env vRi = done.length →
      st'.inStream = todo ++ rest →
      (∀ v ∈ todo, v < W) →
      4 * (acc.length + done.length + todo.length + 1) < W →
      st'.heap.length + todo.length < W →
      ∃ out k, Exec [] W rowLoop st' out k ∧
        BufInv W (acc ++ done ++ todo) out ∧
        out.inStream = rest ∧ out.outStream = st'.outStream ∧
        out.heap.length ≤ st'.heap.length + todo.length ∧
        (∀ u, u ∉ [vBuf, vLen, vCap, vNewCap, vNewBuf, vCopyIdx, vCopyVal, vVal, vRi] →
          out.env u = st'.env u) ∧
        (k + 8 * st'.env vCap ≤ 8 * out.env vCap + 25 * todo.length + 1) by
    simpa using this [] r st (by simpa using hinv) (by simpa using hR) hRi hin hvals
      (by simpa using hcap_bound) hheap_bound
  intro done todo
  induction todo generalizing done with
  | nil =>
    intro st' hinv' hR' hRi' hin' _ hW' _
    refine ⟨st', 1, ?_, by simpa using hinv', by simpa using hin', rfl,
      by simp, fun _ _ => rfl, by omega⟩
    apply Exec.whileFalse
    simp [evalExpr, evalBinOp, hRi', hR', hw, show done.length < W by omega]
  | cons x xs ih =>
    intro st' hinv' hR' hRi' hin' hv' hW' hh'
    have hxW : x < W := hv' x List.mem_cons_self
    have hcap2 : 2 * st'.env vCap < W := by
      have hc := hinv'.cap_le
      simp only [List.length_append, List.length_cons] at hc hW'
      omega
    have hR_W : done.length + (xs.length + 1) < W := by simp only [List.length_cons] at hW'; omega
    have hRi_W : done.length < W := by omega
    have hRi1_W : done.length + 1 < W := by omega
    obtain ⟨st1, k1, hp1, hinv1, _, hin1, hout1, hh1, henv1, hk1⟩ :=
      readPush_exec vVal (by decide) (tmp_ne_reg 7)
        hw (acc ++ done) x (xs ++ rest) st' hinv' hin' hxW hcap2 (by simp at hh'; omega)
    have hRi1 : st1.env vRi = done.length := by
      rw [henv1 vRi (by decide) (by decide), hRi']
    let st2 := { st1 with env := st1.env.set vRi (done.length + 1) }
    have hinc : Exec [] W (.setVar vRi (.bin .add (.var vRi) (.lit 1))) st1 st2 1 := by
      apply Exec.setVar
      simp [evalExpr, evalBinOp, hRi1, hRi_W, hw, hRi1_W]
    have hinv2 : BufInv W (acc ++ (done ++ [x])) st2 := by
      have happ : acc ++ (done ++ [x]) = acc ++ done ++ [x] := (List.append_assoc _ _ _).symm
      rw [happ]
      exact hinv1.set_other vRi (done.length + 1) (by decide) (by decide) (by decide) (fun i => reg_ne_tmp i 13)
    have hR2 : st2.env vR = (done ++ [x]).length + xs.length := by
      simp only [st2, vR, vRi, env_set_tmp_ne (by decide : 13 ≠ 12)]
      rw [henv1 vR (by decide) (by decide), hR']; simp; omega
    have hh2_le : st2.heap.length ≤ st'.heap.length + 1 := by
      change st1.heap.length ≤ _; rcases hh1 with h | h <;> omega
    obtain ⟨out, k2, hloop, hinvO, hinO, houtO, hhO, henvO, hk2⟩ :=
      ih (done ++ [x]) st2 hinv2 hR2 (by simp [st2]) hin1
        (fun v hv => hv' v (List.mem_cons_of_mem _ hv))
        (by simp at hW' ⊢; omega) (by simp at hh' ⊢; omega)
    have hguard : evalExpr W st'.env (.bin .less (.var vRi) (.var vR)) = some 1 := by
      simp [evalExpr, evalBinOp, hRi', hR', hRi_W, hR_W, hw]
    refine ⟨out, 1 + (k1 + 1) + k2, Exec.whileTrue hguard (by decide) (Exec.seq hp1 hinc) hloop,
      by simpa [List.append_assoc] using hinvO, hinO, houtO.trans hout1, by simp; omega, ?_, ?_⟩
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
      rw [henvO u (by simp [hu])]
      simp only [st2, Env.set_ne _ _ hu.2.2.2.2.2.2.2.2]
      exact henv1 u hu.2.2.2.2.2.2.2.1 (by simp [hu])
    · have hcap2_eq : st2.env vCap = st1.env vCap := by simp [st2, vCap, vRi]
      rw [hcap2_eq] at hk2
      simp only [List.length_cons]
      omega

/-- Exact execution of `tableLoop` on `rows : List (List ℕ)`. -/
private theorem tableLoop_exec {W : ℕ} (hw : 1 < W) (rows : List (List ℕ)) (rest : List ℕ)
    (acc : List ℕ) (st : State)
    (hinv : BufInv W acc st) (hT : st.env vT = rows.length) (hTi : st.env vTi = 0)
    (hin : st.inStream = rows.flatMap (fun r => r.length :: r) ++ rest)
    (hvals : ∀ v ∈ rows.flatMap (fun r => r.length :: r), v < W)
    (hcap_bound : 4 * (acc.length + (rows.flatMap (fun r => r.length :: r)).length + 1) < W)
    (hheap_bound : st.heap.length + (rows.flatMap (fun r => r.length :: r)).length < W) :
    ∃ out k, Exec [] W tableLoop st out k ∧
      BufInv W (acc ++ rows.flatMap (fun r => r.length :: r)) out ∧
      out.inStream = rest ∧ out.outStream = st.outStream ∧
      out.heap.length ≤ st.heap.length + (rows.flatMap (fun r => r.length :: r)).length ∧
      (∀ u, u ∉ [vBuf, vLen, vCap, vNewCap, vNewBuf, vCopyIdx, vCopyVal, vVal, vR, vRi, vTi] →
        out.env u = st.env u) ∧
      (k + 8 * st.env vCap ≤
        8 * out.env vCap + 30 * (rows.flatMap (fun r => r.length :: r)).length + 1) := by
  let encR : List ℕ → List ℕ := fun r => r.length :: r
  suffices ∀ (done todo : List (List ℕ)) (st' : State),
      BufInv W (acc ++ done.flatMap encR) st' →
      st'.env vT = done.length + todo.length →
      st'.env vTi = done.length →
      st'.inStream = todo.flatMap encR ++ rest →
      (∀ v ∈ todo.flatMap encR, v < W) →
      4 * (acc.length + (done.flatMap encR).length + (todo.flatMap encR).length + 1) < W →
      st'.heap.length + (todo.flatMap encR).length < W →
      ∃ out k, Exec [] W tableLoop st' out k ∧
        BufInv W (acc ++ done.flatMap encR ++ todo.flatMap encR) out ∧
        out.inStream = rest ∧ out.outStream = st'.outStream ∧
        out.heap.length ≤ st'.heap.length + (todo.flatMap encR).length ∧
        (∀ u, u ∉ [vBuf, vLen, vCap, vNewCap, vNewBuf, vCopyIdx, vCopyVal, vVal, vR, vRi, vTi] →
          out.env u = st'.env u) ∧
        (k + 8 * st'.env vCap ≤ 8 * out.env vCap + 30 * (todo.flatMap encR).length + 1) by
    simpa [encR] using this [] rows st (by simpa using hinv) (by simpa using hT) hTi hin hvals
      (by simpa [encR] using hcap_bound) (by simpa [encR] using hheap_bound)
  intro done todo
  induction todo generalizing done with
  | nil =>
    intro st' hinv' hT' hTi' hin' _ hW' _
    have hd_le : done.length ≤ (done.flatMap encR).length := by
      induction done with
      | nil => simp
      | cons r rs ih => simp [encR]; omega
    refine ⟨st', 1, ?_, by simpa using hinv', by simpa using hin', rfl,
      by simp, fun _ _ => rfl, by omega⟩
    apply Exec.whileFalse
    simp [evalExpr, evalBinOp, hTi', hT', hw, show done.length < W by omega]
  | cons r rs ih =>
    intro st' hinv' hT' hTi' hin' hv' hW' hh'
    set dEnc := done.flatMap encR
    set rsEnc := rs.flatMap encR
    have htEnc : (r :: rs).flatMap encR = r.length :: (r ++ rsEnc) := by
      simp [encR, rsEnc, List.flatMap_cons]
    have htLen : ((r :: rs).flatMap encR).length =
        1 + r.length + rsEnc.length := by rw [htEnc]; simp; omega
    have hrlenW : r.length < W := hv' r.length (by rw [htEnc]; simp)
    have hd_le : done.length ≤ dEnc.length := by
      dsimp only [dEnc]; induction done with
      | nil => simp
      | cons a as iha => simp [encR]; omega
    have hrs_le : rs.length ≤ rsEnc.length := by
      dsimp only [rsEnc]; induction rs with
      | nil => simp
      | cons a as iha => simp [encR]; omega
    have hT_W : done.length + (rs.length + 1) < W := by omega
    have hTi_W : done.length < W := by omega
    have hTi1_W : done.length + 1 < W := by omega
    have hcap2 : 2 * st'.env vCap < W := by
      have hc := hinv'.cap_le
      simp only [List.length_append] at hc
      omega
    obtain ⟨st1, k1, hp1, hinv1, hR1, hin1, hout1, hh1, henv1, hk1⟩ :=
      readPush_exec vR (by decide) (tmp_ne_reg 12)
        hw (acc ++ dEnc) r.length (r ++ rsEnc ++ rest) st' hinv'
        (by rw [hin', htEnc]; simp [List.append_assoc]) hrlenW hcap2 (by omega)
    let st2 := { st1 with env := st1.env.set vRi 0 }
    have hset0 : Exec [] W (.setVar vRi (.lit 0)) st1 st2 1 :=
      Exec.setVar st1 (by simp [evalExpr, show 0 < W by omega])
    have hinv2 : BufInv W (acc ++ dEnc ++ [r.length]) st2 :=
      hinv1.set_other vRi 0 (by decide) (by decide) (by decide) (fun i => reg_ne_tmp i 13)
    have hh2_le : st2.heap.length ≤ st'.heap.length + 1 := by
      change st1.heap.length ≤ _; rcases hh1 with h | h <;> omega
    obtain ⟨st3, k2, hrow, hinv3, hin3, hout3, hh3, henv3, hk2⟩ :=
      rowLoop_exec hw r (rsEnc ++ rest) (acc ++ dEnc ++ [r.length]) st2 hinv2
        (by simp [st2, vR, vRi, hR1]) (by simp [st2])
        (by simpa [List.append_assoc] using hin1)
        (fun v hv => hv' v (by rw [htEnc]; simp [hv]))
        (by simp; omega) (by omega)
    have hTi3 : st3.env vTi = done.length := by
      rw [henv3 vTi (by decide)]
      simp only [st2, vTi, vRi, env_set_tmp_ne (by decide : 13 ≠ 11)]
      rw [henv1 vTi (by decide) (by decide), hTi']
    let st4 := { st3 with env := st3.env.set vTi (done.length + 1) }
    have hinc : Exec [] W (.setVar vTi (.bin .add (.var vTi) (.lit 1))) st3 st4 1 := by
      apply Exec.setVar
      simp [evalExpr, evalBinOp, hTi3, hTi_W, hw, hTi1_W]
    have hdEnc' : (done ++ [r]).flatMap encR = dEnc ++ (r.length :: r) := by
      simp [dEnc, encR, List.flatMap_append]
    have hinv4 : BufInv W (acc ++ (done ++ [r]).flatMap encR) st4 := by
      have happ : acc ++ (done ++ [r]).flatMap encR =
          acc ++ dEnc ++ [r.length] ++ r := by rw [hdEnc']; simp [List.append_assoc]
      rw [happ]
      exact hinv3.set_other vTi (done.length + 1) (by decide) (by decide) (by decide) (fun i => reg_ne_tmp i 11)
    have hT4 : st4.env vT = (done ++ [r]).length + rs.length := by
      simp only [st4, vT, vTi, env_set_tmp_ne (by decide : 11 ≠ 10)]
      rw [henv3 vT (by decide)]
      simp only [st2, vT, vRi, env_set_tmp_ne (by decide : 13 ≠ 10)]
      rw [henv1 vT (by decide) (by decide), hT']; simp; omega
    obtain ⟨out, k3, hloop, hinvO, hinO, houtO, hhO, henvO, hk3⟩ :=
      ih (done ++ [r]) st4 hinv4 hT4 (by simp [st4]) hin3
        (fun v hv => hv' v (by rw [htEnc]; simp [hv]))
        (by rw [hdEnc']; simp; omega)
        (by change st3.heap.length + rsEnc.length < W; omega)
    have hguard : evalExpr W st'.env (.bin .less (.var vTi) (.var vT)) = some 1 := by
      simp [evalExpr, evalBinOp, hTi', hT', hTi_W, hT_W, hw]
    refine ⟨out, 1 + (k1 + (1 + (k2 + 1))) + k3,
      Exec.whileTrue hguard (by decide)
        (Exec.seq hp1 (Exec.seq hset0 (Exec.seq hrow hinc))) hloop,
      ?_, hinO, houtO.trans (hout3.trans hout1),
      by change out.heap.length ≤ _; change out.heap.length ≤ st3.heap.length + _ at hhO; omega, ?_, ?_⟩
    · rw [hdEnc'] at hinvO; rw [htEnc]
      simpa [List.append_assoc] using hinvO
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
      rw [henvO u (by simp [hu])]
      simp only [st4, Env.set_ne _ _ hu.2.2.2.2.2.2.2.2.2.2]
      rw [henv3 u (by simp [hu])]
      simp only [st2, Env.set_ne _ _ hu.2.2.2.2.2.2.2.2.2.1]
      exact henv1 u hu.2.2.2.2.2.2.2.2.1 (by simp [hu])
    · have hc2 : st2.env vCap = st1.env vCap := by simp [st2, vCap, vRi]
      have hc4 : st4.env vCap = st3.env vCap := by simp [st4, vCap, vTi]
      rw [hc2] at hk2; rw [hc4] at hk3
      rw [htLen]; omega

/-- Exact execution of `secLoop` on `secs : List (List (List ℕ))`. -/
private theorem secLoop_exec {W : ℕ} (hw : 1 < W) (secs : List (List (List ℕ))) (rest : List ℕ)
    (acc : List ℕ) (st : State)
    (hinv : BufInv W acc st) (hS : st.env vS = secs.length) (hSi : st.env vSi = 0)
    (hin : st.inStream =
      secs.flatMap (fun t => t.length :: t.flatMap (fun r => r.length :: r)) ++ rest)
    (hvals : ∀ v ∈ secs.flatMap (fun t => t.length :: t.flatMap (fun r => r.length :: r)), v < W)
    (hcap_bound : 4 * (acc.length +
      (secs.flatMap (fun t => t.length :: t.flatMap (fun r => r.length :: r))).length + 1) < W)
    (hheap_bound : st.heap.length +
      (secs.flatMap (fun t => t.length :: t.flatMap (fun r => r.length :: r))).length < W) :
    ∃ out k, Exec [] W secLoop st out k ∧
      BufInv W (acc ++ secs.flatMap (fun t => t.length :: t.flatMap (fun r => r.length :: r))) out ∧
      out.inStream = rest ∧ out.outStream = st.outStream ∧
      out.heap.length ≤ st.heap.length +
        (secs.flatMap (fun t => t.length :: t.flatMap (fun r => r.length :: r))).length ∧
      (k + 8 * st.env vCap ≤ 8 * out.env vCap +
        35 * (secs.flatMap (fun t => t.length :: t.flatMap (fun r => r.length :: r))).length + 1) := by
  let encT : List (List ℕ) → List ℕ := fun t => t.length :: t.flatMap (fun r => r.length :: r)
  suffices ∀ (done todo : List (List (List ℕ))) (st' : State),
      BufInv W (acc ++ done.flatMap encT) st' →
      st'.env vS = done.length + todo.length →
      st'.env vSi = done.length →
      st'.inStream = todo.flatMap encT ++ rest →
      (∀ v ∈ todo.flatMap encT, v < W) →
      4 * (acc.length + (done.flatMap encT).length + (todo.flatMap encT).length + 1) < W →
      st'.heap.length + (todo.flatMap encT).length < W →
      ∃ out k, Exec [] W secLoop st' out k ∧
        BufInv W (acc ++ done.flatMap encT ++ todo.flatMap encT) out ∧
        out.inStream = rest ∧ out.outStream = st'.outStream ∧
        out.heap.length ≤ st'.heap.length + (todo.flatMap encT).length ∧
        (k + 8 * st'.env vCap ≤ 8 * out.env vCap + 35 * (todo.flatMap encT).length + 1) by
    simpa [encT] using this [] secs st (by simpa using hinv) (by simpa using hS) hSi hin hvals
      (by simpa [encT] using hcap_bound) (by simpa [encT] using hheap_bound)
  intro done todo
  induction todo generalizing done with
  | nil =>
    intro st' hinv' hS' hSi' hin' _ hW' _
    have hd_le : done.length ≤ (done.flatMap encT).length := by
      induction done with
      | nil => simp
      | cons a as iha => simp [encT]; omega
    refine ⟨st', 1, ?_, by simpa using hinv', by simpa using hin', rfl, by simp, by omega⟩
    apply Exec.whileFalse
    simp [evalExpr, evalBinOp, hSi', hS', hw, show done.length < W by omega]
  | cons t ts ih =>
    intro st' hinv' hS' hSi' hin' hv' hW' hh'
    set dEnc := done.flatMap encT
    set tRows := t.flatMap (fun r => r.length :: r)
    set tsEnc := ts.flatMap encT
    have htEnc : (t :: ts).flatMap encT = t.length :: (tRows ++ tsEnc) := by
      simp [encT, tRows, tsEnc, List.flatMap_cons]
    have htLen : ((t :: ts).flatMap encT).length = 1 + tRows.length + tsEnc.length := by
      rw [htEnc]; simp; omega
    have htlenW : t.length < W := hv' t.length (by rw [htEnc]; simp)
    have hd_le : done.length ≤ dEnc.length := by
      dsimp only [dEnc]; induction done with
      | nil => simp
      | cons a as iha => simp [encT]; omega
    have hts_le : ts.length ≤ tsEnc.length := by
      dsimp only [tsEnc]; induction ts with
      | nil => simp
      | cons a as iha => simp [encT]; omega
    have hS_W : done.length + (ts.length + 1) < W := by omega
    have hSi_W : done.length < W := by omega
    have hSi1_W : done.length + 1 < W := by omega
    have hcap2 : 2 * st'.env vCap < W := by
      have hc := hinv'.cap_le; simp only [List.length_append] at hc; omega
    obtain ⟨st1, k1, hp1, hinv1, hT1, hin1, hout1, hh1, henv1, hk1⟩ :=
      readPush_exec vT (by decide) (tmp_ne_reg 10)
        hw (acc ++ dEnc) t.length (tRows ++ tsEnc ++ rest) st' hinv'
        (by rw [hin', htEnc]; simp [List.append_assoc]) htlenW hcap2 (by omega)
    let st2 := { st1 with env := st1.env.set vTi 0 }
    have hset0 : Exec [] W (.setVar vTi (.lit 0)) st1 st2 1 :=
      Exec.setVar st1 (by simp [evalExpr, show 0 < W by omega])
    have hinv2 : BufInv W (acc ++ dEnc ++ [t.length]) st2 :=
      hinv1.set_other vTi 0 (by decide) (by decide) (by decide) (fun i => reg_ne_tmp i 11)
    have hh2_le : st2.heap.length ≤ st'.heap.length + 1 := by
      change st1.heap.length ≤ _; rcases hh1 with h | h <;> omega
    obtain ⟨st3, k2, htbl, hinv3, hin3, hout3, hh3, henv3, hk2⟩ :=
      tableLoop_exec hw t (tsEnc ++ rest) (acc ++ dEnc ++ [t.length]) st2 hinv2
        (by simp [st2, vT, vTi, hT1]) (by simp [st2])
        (by simpa [tRows, List.append_assoc] using hin1)
        (fun v hv => hv' v (by rw [htEnc]; simp [tRows, hv]))
        (by change 4 * ((acc ++ dEnc ++ [t.length]).length + tRows.length + 1) < W; simp; omega)
        (by change st2.heap.length + tRows.length < W; omega)
    have hSi3 : st3.env vSi = done.length := by
      rw [henv3 vSi (by decide)]
      simp only [st2, vSi, vTi, env_set_tmp_ne (by decide : 11 ≠ 9)]
      rw [henv1 vSi (by decide) (by decide), hSi']
    let st4 := { st3 with env := st3.env.set vSi (done.length + 1) }
    have hinc : Exec [] W (.setVar vSi (.bin .add (.var vSi) (.lit 1))) st3 st4 1 := by
      apply Exec.setVar
      simp [evalExpr, evalBinOp, hSi3, hSi_W, hw, hSi1_W]
    have hdEnc' : (done ++ [t]).flatMap encT = dEnc ++ (t.length :: tRows) := by
      simp [dEnc, encT, tRows, List.flatMap_append]
    have hinv4 : BufInv W (acc ++ (done ++ [t]).flatMap encT) st4 := by
      have happ : acc ++ (done ++ [t]).flatMap encT =
          acc ++ dEnc ++ [t.length] ++ tRows := by rw [hdEnc']; simp [List.append_assoc]
      rw [happ]
      exact hinv3.set_other vSi (done.length + 1) (by decide) (by decide) (by decide) (fun i => reg_ne_tmp i 9)
    have hS4 : st4.env vS = (done ++ [t]).length + ts.length := by
      simp only [st4, vS, vSi, env_set_tmp_ne (by decide : 9 ≠ 8)]
      rw [henv3 vS (by decide)]
      simp only [st2, vS, vTi, env_set_tmp_ne (by decide : 11 ≠ 8)]
      rw [henv1 vS (by decide) (by decide), hS']; simp; omega
    obtain ⟨out, k3, hloop, hinvO, hinO, houtO, hhO, hk3⟩ :=
      ih (done ++ [t]) st4 hinv4 hS4 (by simp [st4]) hin3
        (fun v hv => hv' v (by rw [htEnc]; simp [hv]))
        (by rw [hdEnc']; simp; omega)
        (by change st3.heap.length + tsEnc.length < W; change st3.heap.length ≤ st2.heap.length + tRows.length at hh3; omega)
    have hguard : evalExpr W st'.env (.bin .less (.var vSi) (.var vS)) = some 1 := by
      simp [evalExpr, evalBinOp, hSi', hS', hSi_W, hS_W, hw]
    refine ⟨out, 1 + (k1 + (1 + (k2 + 1))) + k3,
      Exec.whileTrue hguard (by decide)
        (Exec.seq hp1 (Exec.seq hset0 (Exec.seq htbl hinc))) hloop,
      ?_, hinO, houtO.trans (hout3.trans hout1),
      by
        change out.heap.length ≤ st3.heap.length + tsEnc.length at hhO
        change st3.heap.length ≤ st2.heap.length + tRows.length at hh3
        omega, ?_⟩
    · rw [hdEnc'] at hinvO; rw [htEnc]
      simpa [List.append_assoc] using hinvO
    · have hc2 : st2.env vCap = st1.env vCap := by simp [st2, vCap, vTi]
      have hc4 : st4.env vCap = st3.env vCap := by simp [st4, vCap, vSi]
      rw [hc2] at hk2; rw [hc4] at hk3
      change k2 + 8 * st1.env vCap ≤ 8 * st3.env vCap + 30 * tRows.length + 1 at hk2
      rw [htLen]; omega

/-! ## 6. Complete prelude execution: `loadSectionsAndBits` establishes `Handles.View 2` -/

private theorem readBitsLoop_exec {W : ℕ} (hw : 1 < W) (done todo rest : List ℕ)
    (heap : FullHeap) (env : Env) (out : List ℕ)
    (hLen : env vXsLen = done.length + todo.length)
    (hBi : env vBi = done.length)
    (hArr2 : env vArr2 = heap.length)
    (hlenW : done.length + todo.length < W) (hhW : heap.length < W)
    (hv : ∀ x ∈ todo, x < W) :
    ∃ env', Exec [] W
      (.whileLoop (.bin .less (.var vBi) (.var vXsLen))
        (.seq (.readIn vVal)
          (.seq (.store (.var vArr2) (.var vBi) (.var vVal))
            (.setVar vBi (.bin .add (.var vBi) (.lit 1))))))
      ⟨env, heap ++ [(done ++ List.replicate todo.length 0).toArray], todo ++ rest, out⟩
      ⟨env', heap ++ [(done ++ todo).toArray], rest, out⟩ (4 * todo.length + 1) ∧
      ∀ u, u ≠ vVal → u ≠ vBi → env' u = env u := by
  induction todo generalizing done env with
  | nil =>
    refine ⟨env, ?_, fun _ _ _ => rfl⟩
    simp only [List.length_nil, List.replicate_zero, List.append_nil, List.nil_append,
      Nat.mul_zero, Nat.zero_add, Nat.add_zero] at *
    apply Exec.whileFalse
    simp [evalExpr, evalBinOp, hBi, hLen, hlenW, hw]
  | cons x xs ih =>
    set a := (done ++ List.replicate (x :: xs).length 0).toArray
    have hi : done.length < a.size := by simp [a]
    have hidxW : done.length < W := by simp at hlenW; omega
    have hnextW : done.length + 1 < W := by simp at hlenW; omega
    have hxW : x < W := hv x List.mem_cons_self
    let st0 : State := ⟨env, heap ++ [a], (x :: xs) ++ rest, out⟩
    let st1 : State := ⟨env.set vVal x, heap ++ [a], xs ++ rest, out⟩
    let st2 : State := ⟨env.set vVal x, heap ++ [a.set done.length x hi], xs ++ rest, out⟩
    let st3 : State := ⟨(env.set vVal x).set vBi (done.length + 1),
      heap ++ [a.set done.length x hi], xs ++ rest, out⟩
    have hr : Exec [] W (.readIn vVal) st0 st1 1 := Exec.readIn st0 rfl hxW
    have hs : Exec [] W (.store (.var vArr2) (.var vBi) (.var vVal)) st1 st2 1 := by
      have h := Exec.store (procs := []) (W := W) (blkE := .var vArr2) (idxE := .var vBi)
        (valE := .var vVal) (b := heap.length) (idx := done.length) (v := x) (a := a) st1
        (by simp only [evalExpr, st1]; rw [Env.set_ne _ _ (by decide : vArr2 ≠ vVal), hArr2]; simp [hhW])
        (by simp only [evalExpr, st1]; rw [Env.set_ne _ _ (by decide : vBi ≠ vVal), hBi]; simp [hidxW])
        (by simp only [evalExpr, st1]; rw [Env.set_self]; simp [hxW]) (by simp [st1]) hi
      simpa [st1, st2, List.set_append_right] using h
    have ha : Exec [] W (.setVar vBi (.bin .add (.var vBi) (.lit 1))) st2 st3 1 := by
      apply Exec.setVar
      simp [evalExpr, evalBinOp, st2, Env.set_ne _ _ (by decide : vBi ≠ vVal), hBi, hidxW, hw, hnextW]
    have harr : a.set done.length x hi =
        ((done ++ [x]) ++ List.replicate xs.length 0).toArray := by
      simp [a, List.replicate_succ, List.set_append_right, List.append_assoc]
    obtain ⟨env', hloop, henv⟩ := ih (done ++ [x]) ((env.set vVal x).set vBi (done.length + 1))
      (by simp [Env.set_ne _ _ (by decide : vXsLen ≠ vBi), Env.set_ne _ _ (by decide : vXsLen ≠ vVal), hLen]; omega)
      (by simp) (by simp [Env.set_ne _ _ (by decide : vArr2 ≠ vBi), Env.set_ne _ _ (by decide : vArr2 ≠ vVal), hArr2])
      (by simp at hlenW ⊢; omega) (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))
    have hloop' : Exec [] W
        (.whileLoop (.bin .less (.var vBi) (.var vXsLen))
          (.seq (.readIn vVal)
            (.seq (.store (.var vArr2) (.var vBi) (.var vVal))
              (.setVar vBi (.bin .add (.var vBi) (.lit 1))))))
        st3 ⟨env', heap ++ [(done ++ x :: xs).toArray], rest, out⟩
        (4 * xs.length + 1) := by simpa [st3, harr, List.append_assoc] using hloop
    have hguard : evalExpr W env (.bin .less (.var vBi) (.var vXsLen)) = some 1 := by
      have hlenW' : done.length + (xs.length + 1) < W := by simpa using hlenW
      simp [evalExpr, evalBinOp, hBi, hLen, hidxW, hlenW', hw]
    refine ⟨env', ?_, fun u hu1 hu2 => ?_⟩
    · have hrun := Exec.whileTrue hguard (by decide) (Exec.seq hr (Exec.seq hs ha)) hloop'
      simpa [st0, a, List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hrun
    · rw [henv u hu1 hu2]
      simp [Env.set_ne _ _ hu1, Env.set_ne _ _ hu2]

/-- End-to-end execution of `loadSectionsAndBits`: from initial `inStream = Code.encode (secs, xs)`,
runs in `O(rawCode.length + xs.length + 1)` steps and produces a physical state `t` with
`Handles.View 2 s t`, where `s` is the exact `Resident` logical state for `(Code.encode secs, xs)`. -/
theorem loadSectionsAndBits_exec {W limit : ℕ}
    (secs : List (List (List ℕ))) (xs : List ℕ)
    (rawCode : List ℕ := Code.encode (Value := ℕ) secs)
    (hraw : rawCode = Code.encode (Value := ℕ) secs)
    (hw : 1 < W) (hlimit : limit + 2 < W)
    (hsize : 8 * (rawCode.length + xs.length + 4) < W)
    (hvals_sec : ∀ v ∈ rawCode, v < W)
    (hvals_xs : ∀ v ∈ xs, v < W) :
    let init : State := ⟨Env.empty, [], Code.encode (Value := ℕ) (secs, xs), []⟩
    let logical : State :=
      ⟨(Env.empty.set 0 rawCode.length).set 1 xs.length, [rawCode.toArray, xs.toArray], [], []⟩
    ∃ t k, Exec [] W loadSectionsAndBits init t k ∧
      k ≤ 65 * (rawCode.length + xs.length + 1) ∧
      t.heap.length ≤ rawCode.length + 3 ∧
      View 2 logical t ∧
      Resident limit W (rawCode, xs) logical := by
  intro init logical
  have hcode_pair : Code.encode (Value := ℕ) (secs, xs) =
      rawCode ++ (xs.length :: xs) := by
    rw [hraw]
    change Code.encode (Value := ℕ) secs ++ Code.encode (Value := ℕ) xs = _
    rw [code_list_nat]
  have hsec_eq : rawCode = secs.length ::
      secs.flatMap (fun t => t.length :: t.flatMap (fun r => r.length :: r)) := by
    rw [hraw, code_sections_nat]
  set tailEnc := secs.flatMap (fun t => t.length :: t.flatMap (fun r => r.length :: r))
  have hraw_len : rawCode.length = 1 + tailEnc.length := by rw [hsec_eq]; simp; omega
  have hsecLenW : secs.length < W := hvals_sec secs.length (by rw [hsec_eq]; simp)
  have hxsLenW : xs.length < W := by omega
  -- Step 1: initialize cap := 1, buf := alloc 1 0, len := 0
  let st1 := { init with env := init.env.set vCap 1 }
  let st2 := { st1 with env := st1.env.set vBuf 0, heap := [Array.replicate 1 0] }
  let st3 := { st2 with env := st2.env.set vLen 0 }
  have hs1 : Exec [] W (.setVar vCap (.lit 1)) init st1 1 :=
    Exec.setVar init (by simp [evalExpr, hw])
  have hs2 : Exec [] W (.alloc vBuf (.var vCap) (.lit 0)) st1 st2 2 := by
    apply Exec.alloc
    · simp [evalExpr, st1, hw]
    · simp [evalExpr, show 0 < W by omega]
    · simp [st1, init]; omega
  have hs3 : Exec [] W (.setVar vLen (.lit 0)) st2 st3 1 :=
    Exec.setVar st2 (by simp [evalExpr, show 0 < W by omega])
  have hinv3 : BufInv W [] st3 :=
    { cap_pos := by simp [st3, st2, st1, vCap, vLen, vBuf]
      len_eq := by simp [st3]
      len_le := by simp [st3, st2, st1, vCap, vLen, vBuf]
      cap_le := by simp [st3, st2, st1, vCap, vLen, vBuf]
      buf_lt := by simp [st3, st2, vBuf, vLen]
      buf_eq := by simp [st3, st2, st1, vBuf, vCap, vLen]
      vals_lt := fun _ h => by simp at h
      no_regs := fun i => by simp [st3, st2, st1, init, vLen, vBuf, vCap, Env.empty] }
  -- Step 2: readPush vS
  obtain ⟨st4, k4, hp4, hinv4, hS4, hin4, hout4, hh4, _, hk4⟩ :=
    readPush_exec vS (by decide) (tmp_ne_reg 8)
      hw [] secs.length (tailEnc ++ xs.length :: xs) st3 hinv3
      (by simp [st3, st2, st1, init, hcode_pair, hsec_eq]) hsecLenW
      (by simp [st3, st2, st1, vCap, vLen, vBuf]; omega)
      (by simp [st3, st2]; omega)
  let st5 := { st4 with env := st4.env.set vSi 0 }
  have hs5 : Exec [] W (.setVar vSi (.lit 0)) st4 st5 1 :=
    Exec.setVar st4 (by simp [evalExpr, show 0 < W by omega])
  have hinv5 : BufInv W [secs.length] st5 :=
    hinv4.set_other vSi 0 (by decide) (by decide) (by decide) (fun i => reg_ne_tmp i 9)
  have hh5_le : st5.heap.length ≤ 2 := by
    change st4.heap.length ≤ 2; rcases hh4 with h | h <;> simp [st3, st2] at h <;> omega
  -- Step 3: secLoop
  obtain ⟨st6, k6, hsec, hinv6, hin6, hout6, hh6, hk6⟩ :=
    secLoop_exec hw secs (xs.length :: xs) [secs.length] st5 hinv5
      (by simp [st5, vS, vSi, hS4]) (by simp [st5]) hin4
      (fun v hv => hvals_sec v (by rw [hsec_eq]; simp [tailEnc, hv]))
      (by change 4 * ([secs.length].length + tailEnc.length + 1) < W; simp; omega)
      (by change st5.heap.length + tailEnc.length < W; omega)
  have hacc6 : [secs.length] ++ tailEnc = rawCode := by rw [hsec_eq]; rfl
  rw [hacc6] at hinv6
  -- Step 4: shrinkStmt
  have hh6_le : st6.heap.length ≤ rawCode.length + 1 := by
    change st6.heap.length ≤ st5.heap.length + tailEnc.length at hh6
    omega
  have hh6_W : st6.heap.length < W := by omega
  have hbuf6_W : st6.env vBuf < W := hinv6.buf_lt.trans hh6_W
  have hrawW : rawCode.length < W := by omega
  let st7 := { st6 with
    env := st6.env.set vArr1 st6.heap.length
    heap := st6.heap ++ [Array.replicate rawCode.length 0] }
  let st8 := { st7 with env := st7.env.set vCopyIdx 0 }
  have hs7 : Exec [] W (.alloc vArr1 (.var vLen) (.lit 0)) st6 st7 (rawCode.length + 1) := by
    apply Exec.alloc
    · simp [evalExpr, hinv6.len_eq, hrawW]
    · simp [evalExpr, show 0 < W by omega]
    · exact hh6_W
  have hs8 : Exec [] W (.setVar vCopyIdx (.lit 0)) st7 st8 1 :=
    Exec.setVar st7 (by simp [evalExpr, show 0 < W by omega])
  have hsrc8 : st8.heap[st6.env vBuf]? =
      some (rawCode ++ List.replicate (st6.env vCap - rawCode.length) 0).toArray := by
    simp [st8, st7, List.getElem?_append_left hinv6.buf_lt, hinv6.buf_eq]
  have hdst8 : st8.heap[st6.heap.length]? = some (List.replicate (rawCode.length + 0) 0).toArray := by
    simp [st8, st7]
  obtain ⟨st9, hcp9, hin9, hout9, hh9, henv9⟩ :=
    copyLoop_exec (src := vBuf) (dst := vArr1) (lenV := vLen) (idxV := vCopyIdx)
      (tmpV := vCopyVal) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (tmp_ne_reg 6) (tmp_ne_reg 5)
      hw rawCode 0 hinv6.vals_lt hrawW st8 (st6.env vBuf) st6.heap.length
      (by simp [st8, st7, vBuf, vArr1, vCopyIdx])
      (by simp [st8, st7, vArr1, vCopyIdx])
      (by simp [st8, st7, vLen, vArr1, vCopyIdx, hinv6.len_eq])
      hbuf6_W hh6_W (Nat.ne_of_lt hinv6.buf_lt)
      ⟨st6.env vCap - rawCode.length, hsrc8⟩ hdst8 (by simp [st8])
  have hh9_eq : st9.heap = st6.heap ++ [rawCode.toArray] := by
    simpa [st8, st7, List.set_append_right] using hh9
  -- Step 5: readBitsStmt
  let st10 := { st9 with env := st9.env.set vXsLen xs.length, inStream := xs }
  let st11 := { st10 with
    env := st10.env.set vArr2 st9.heap.length
    heap := st9.heap ++ [Array.replicate xs.length 0] }
  let st12 := { st11 with env := st11.env.set vBi 0 }
  have hs10 : Exec [] W (.readIn vXsLen) st9 st10 1 :=
    Exec.readIn st9 (hin9.trans hin6) hxsLenW
  have hh9_W : st9.heap.length < W := by rw [hh9_eq]; simp; omega
  have hs11 : Exec [] W (.alloc vArr2 (.var vXsLen) (.lit 0)) st10 st11 (xs.length + 1) := by
    apply Exec.alloc
    · simp [evalExpr, st10, hxsLenW]
    · simp [evalExpr, show 0 < W by omega]
    · exact hh9_W
  have hs12 : Exec [] W (.setVar vBi (.lit 0)) st11 st12 1 :=
    Exec.setVar st11 (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨env13, hbits, henv13⟩ :=
    readBitsLoop_exec hw [] xs [] st9.heap st12.env st9.outStream
      (by simp [st12, st11, st10, vXsLen, vArr2, vBi])
      (by simp [st12]) (by simp [st12, st11, vArr2, vBi])
      (by simpa using hxsLenW) hh9_W hvals_xs
  let st13 : State := ⟨env13, st9.heap ++ [xs.toArray], [], st9.outStream⟩
  have hbits' : Exec [] W
      (.whileLoop (.bin .less (.var vBi) (.var vXsLen))
        (.seq (.readIn vVal)
          (.seq (.store (.var vArr2) (.var vBi) (.var vVal))
            (.setVar vBi (.bin .add (.var vBi) (.lit 1))))))
      st12 st13 (4 * xs.length + 1) := by
    simpa [st13, st12, st11, st10] using hbits
  -- Step 6: handoffStmt
  have hlen13 : st13.env vLen = rawCode.length := by
    change env13 vLen = _
    rw [henv13 vLen (by decide) (by decide)]
    simp only [st12, st11, st10, vLen, vBi, vArr2, vXsLen,
      env_set_tmp_ne (by decide : 17 ≠ 1), env_set_tmp_ne (by decide : 16 ≠ 1),
      env_set_tmp_ne (by decide : 15 ≠ 1)]
    rw [henv9 vLen (by decide) (by decide)]
    simp [st8, st7, vLen, vArr1, vCopyIdx, hinv6.len_eq]
  have hxsLen13 : st13.env vXsLen = xs.length := by
    change env13 vXsLen = _
    rw [henv13 vXsLen (by decide) (by decide)]
    simp [st12, st11, st10, vXsLen, vArr2, vBi]
  have harr1_13 : st13.env vArr1 = st6.heap.length := by
    change env13 vArr1 = _
    rw [henv13 vArr1 (by decide) (by decide)]
    simp only [st12, st11, st10, vArr1, vBi, vArr2, vXsLen,
      env_set_tmp_ne (by decide : 17 ≠ 14), env_set_tmp_ne (by decide : 16 ≠ 14),
      env_set_tmp_ne (by decide : 15 ≠ 14)]
    rw [henv9 vArr1 (by decide) (by decide)]
    simp [st8, st7, vArr1, vCopyIdx]
  have harr2_13 : st13.env vArr2 = st6.heap.length + 1 := by
    change env13 vArr2 = _
    rw [henv13 vArr2 (by decide) (by decide)]
    simp [st12, st11, vArr2, vBi, hh9_eq]
  have hreg13 : ∀ i, st13.env (reg i) = 0 := fun i => by
    have hne : ∀ k, reg i ≠ tmp k := reg_ne_tmp i
    change env13 (reg i) = 0
    rw [henv13 (reg i) (hne 7) (hne 17)]
    simp only [st12, st11, st10, Env.set_ne _ _ (hne 17), Env.set_ne _ _ (hne 16),
      Env.set_ne _ _ (hne 15)]
    rw [henv9 (reg i) (hne 5) (hne 6)]
    simp only [st8, st7, Env.set_ne _ _ (hne 5), Env.set_ne _ _ (hne 14)]
    exact hinv6.no_regs i
  let st14 := { st13 with env := st13.env.set (reg 0) rawCode.length }
  let st15 := { st14 with env := st14.env.set (reg 1) xs.length }
  let st16 := { st15 with env := st15.env.set (ptr 0) st6.heap.length }
  let st17 := { st16 with env := st16.env.set (ptr 1) (st6.heap.length + 1) }
  let st18 := { st17 with env := st17.env.set gap st6.heap.length }
  have hne_tmp : ∀ k, tmp k ≠ reg 0 ∧ tmp k ≠ reg 1 ∧ tmp k ≠ ptr 0 ∧ tmp k ≠ ptr 1 ∧ tmp k ≠ gap :=
    fun k => by simp [tmp, reg, ptr, gap]; omega
  have hs14 : Exec [] W (.setVar (reg 0) (.var vLen)) st13 st14 1 :=
    Exec.setVar st13 (by simp [evalExpr, hlen13, hrawW])
  have hs15 : Exec [] W (.setVar (reg 1) (.var vXsLen)) st14 st15 1 :=
    Exec.setVar st14 (by simp [evalExpr, st14, Env.set_ne _ _ (hne_tmp 15).1, hxsLen13, hxsLenW])
  have hs16 : Exec [] W (.setVar (ptr 0) (.var vArr1)) st15 st16 1 :=
    Exec.setVar st15 (by
      simp [evalExpr, st15, st14, Env.set_ne _ _ (hne_tmp 14).1, Env.set_ne _ _ (hne_tmp 14).2.1,
        harr1_13, hh6_W])
  have hs17 : Exec [] W (.setVar (ptr 1) (.var vArr2)) st16 st17 1 :=
    Exec.setVar st16 (by
      simp [evalExpr, st16, st15, st14, Env.set_ne _ _ (hne_tmp 16).1,
        Env.set_ne _ _ (hne_tmp 16).2.1, Env.set_ne _ _ (hne_tmp 16).2.2.1,
        harr2_13, show st6.heap.length + 1 < W by omega])
  have hs18 : Exec [] W (.setVar gap (.var vArr1)) st17 st18 1 :=
    Exec.setVar st17 (by
      simp [evalExpr, st17, st16, st15, st14, Env.set_ne _ _ (hne_tmp 14).1,
        Env.set_ne _ _ (hne_tmp 14).2.1, Env.set_ne _ _ (hne_tmp 14).2.2.1,
        Env.set_ne _ _ (hne_tmp 14).2.2.2.1, harr1_13, hh6_W])
  -- Assemble full Exec and prove View 2 logical st18 + Resident
  have hex : Exec [] W loadSectionsAndBits init st18
      (1 + (2 + (1 + (k4 + (1 + (k6 + ((rawCode.length + 1 + (1 + (4 * rawCode.length + 1))) +
        ((1 + (xs.length + 1 + (1 + (4 * xs.length + 1)))) + (1 + (1 + (1 + (1 + 1)))))))))))) :=
    Exec.seq hs1 (Exec.seq hs2 (Exec.seq hs3 (Exec.seq hp4 (Exec.seq hs5 (Exec.seq hsec
      (Exec.seq (Exec.seq hs7 (Exec.seq hs8 hcp9))
        (Exec.seq (Exec.seq hs10 (Exec.seq hs11 (Exec.seq hs12 hbits')))
          (Exec.seq hs14 (Exec.seq hs15 (Exec.seq hs16 (Exec.seq hs17 hs18)))))))))))
  have hcap3 : st3.env vCap = 1 := by simp [st3, st2, st1, vCap, vLen, vBuf]
  have hcap5 : st5.env vCap = st4.env vCap := by simp [st5, vCap, vSi]
  have hcap6_le : st6.env vCap ≤ 2 * (rawCode.length + 1) := hinv6.cap_le
  have hk_le : 1 + (2 + (1 + (k4 + (1 + (k6 + ((rawCode.length + 1 + (1 + (4 * rawCode.length + 1))) +
      ((1 + (xs.length + 1 + (1 + (4 * xs.length + 1)))) + (1 + (1 + (1 + (1 + 1))))))))))) ≤
      65 * (rawCode.length + xs.length + 1) := by
    rw [hcap3] at hk4; rw [hcap5] at hk6
    change k6 + 8 * st4.env vCap ≤ 8 * st6.env vCap + 35 * tailEnc.length + 1 at hk6
    omega
  have hh18_eq : st18.heap = st6.heap ++ [rawCode.toArray, xs.toArray] := by
    simp [st18, st17, st16, st15, st14, st13, hh9_eq]
  have hview : View 2 logical st18 := by
    have haddr : ∀ b, address 2 st18.env b = b + st6.heap.length := fun b => by
      unfold address
      match b with
      | 0 => simp [st18, st17, st16, ptr, gap]
      | 1 => simp [st18, st17, ptr, gap]; omega
      | b + 2 => simp [st18, gap]
    refine ⟨?_, rfl, ?_, le_rfl, ?_, ?_, ?_⟩
    · intro i
      match i with
      | 0 => simp [st18, st17, st16, st15, st14, logical, reg, ptr, gap, Env.set]
      | 1 => simp [st18, st17, st16, st15, logical, reg, ptr, gap, Env.set]
      | i + 2 =>
        have h1 : reg (i + 2) ≠ gap := by change 4 * (i + 2) ≠ 3; omega
        have h2 : reg (i + 2) ≠ ptr 1 := by change 4 * (i + 2) ≠ 5; omega
        have h3 : reg (i + 2) ≠ ptr 0 := by change 4 * (i + 2) ≠ 1; omega
        have h4 : reg (i + 2) ≠ reg 1 := by change 4 * (i + 2) ≠ 4; omega
        have h5 : reg (i + 2) ≠ reg 0 := by change 4 * (i + 2) ≠ 0; omega
        simp only [st18, st17, st16, st15, st14, Env.set_ne _ _ h1, Env.set_ne _ _ h2,
          Env.set_ne _ _ h3, Env.set_ne _ _ h4, Env.set_ne _ _ h5, hreg13 (i + 2)]
        simp [logical, Env.set, Env.empty]
    · exact hout9.trans (hout6.trans hout4)
    · rw [hh18_eq]; simp [logical, st18, gap]; omega
    · intro a b hab; rw [haddr, haddr] at hab; omega
    · intro b
      rw [haddr b, hh18_eq, List.getElem?_append_right (by omega : st6.heap.length ≤ b + st6.heap.length),
        Nat.add_sub_cancel]
  have hres : Resident limit W (rawCode, xs) logical := by
    refine ⟨by omega, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp [logical]; omega
    · intro a ha v hv
      simp only [logical, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hvals_sec v (by simpa using hv)
      · exact hvals_xs v (by simpa using hv)
    · intro n hn
      change n ∈ [rawCode.length, xs.length] at hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl <;> omega
    · intro i hi
      change i < ([rawCode.length, xs.length] : List ℕ).length at hi
      change logical.env i = ([rawCode.length, xs.length] : List ℕ)[i]
      match i with
      | 0 => simp [logical, Env.set]
      | 1 => simp [logical, Env.set]
      | i + 2 => simp at hi
  exact ⟨st18, _, hex, hk_le, by simp [hh18_eq]; omega, hview, hres⟩

/-! ## 7. Compile any `VerifiedRegion (List ℕ × List ℕ → Output)` onto `Trial α r` -/

/-- Full IR program for `Trial α r → Output`: `loadSectionsAndBits`, then `r.code.stmt`,
then `adapt` output writer for `Output`. -/
def trialProg {f : List ℕ × List ℕ → Output} (reg : VerifiedRegion f) : Prog :=
  let output := (Field.root Output reg.limit).output
  let main := Stmt.seq loadSectionsAndBits
    (Stmt.seq reg.code.stmt (adapt (count (A := Output)) (count (A := Output)) output.stmt))
  { mainLocals := main.maxVar, main := main }

theorem trialProg_wf {f : List ℕ × List ℕ → Output} (reg : VerifiedRegion f) :
    (trialProg reg).wf := by
  refine ⟨le_rfl, ⟨loadSectionsAndBits_wf, ⟨reg.code.formed, adapt_formed ..⟩⟩, ?_⟩
  simp [trialProg]

/-- Publish ANY `VerifiedRegion (List ℕ × List ℕ → Output)` directly as a `TDAlgorithm` on
`tdWordRAM operations` accepting `Trial α r`, with linear loader overhead. -/
theorem trial_tdWordRAM {α : Type} [PublicInput α] {r : α → ℕ}
    {f : List ℕ × List ℕ → Output} (reg : VerifiedRegion f) :
    ∃ (C : ℕ) (pc : Type) (_ : Fintype pc) (scale : ℕ)
      (m : TDAlgorithm Instruction pc (Trial α r) Output),
      (∀ z, m.wordBits z ≤ scale * TDMachine.logInputSize z) ∧
      (∀ t : Trial α r,
        Outputs m (tdWordRAM operations) t
          (f (Code.encode (Value := ℕ) (PublicInput.encode t.input),
              (List.ofFn t.bits).map Fin.val))) ∧
      (∀ t : Trial α r,
        let rawCode := Code.encode (Value := ℕ) (PublicInput.encode t.input)
        let xs := (List.ofFn t.bits).map Fin.val
        HaltsWithin m (tdWordRAM operations) t
          (C * (rawCode.length + xs.length + reg.plan.cost (rawCode, xs) + 1))) := by
  let output := (Field.root Output reg.limit).output
  let c := reg.code
  let B := fun (t : Trial α r) =>
    let rawCode := Code.encode (Value := ℕ) (PublicInput.encode t.input)
    let xs := (List.ofFn t.bits).map Fin.val
    rawCode.length + xs.length + reg.plan.cost (rawCode, xs) + 1
  let spec : IOSpec (Trial α r) Output :=
    ⟨fun t y => y = f (Code.encode (Value := ℕ) (PublicInput.encode t.input),
      (List.ofFn t.bits).map Fin.val)⟩
  -- Build `Certificate (trialProg reg) spec B`
  have hcert : Certificate (trialProg reg) spec B := by
    letI := reg.growth
    obtain ⟨Cg, dg, hCg⟩ := reg.growth.bound
    let facOut := overhead (count (A := Output)) (count (A := Output)) * output.factor
    let fac := 65 + c.factor + facOut * (c.factor + 4)
    let W0 := fun (t : Trial α r) =>
      let rawCode := Code.encode (Value := ℕ) (PublicInput.encode t.input)
      let xs := (List.ofFn t.bits).map Fin.val
      8 * (rawCode.length + xs.length + 4) + inputMetric t + reg.limit + 4
    let Wcap := fun (t : Trial α r) =>
      c.range.eval (W0 t) (reg.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode t.input),
        (List.ofFn t.bits).map Fin.val)) + fac * B t + 8
    have hmetric_le : ∀ t : Trial α r,
        inputMetric (Code.encode (Value := ℕ) (PublicInput.encode t.input),
          (List.ofFn t.bits).map Fin.val) ≤ 2 * inputMetric t + 4 := by
      intro t
      set rawCode := Code.encode (Value := ℕ) (PublicInput.encode t.input)
      set xs := (List.ofFn t.bits).map Fin.val
      have ht_code : Code.encode (Value := ℕ) t = rawCode ++ (xs.length :: xs) := by
        rw [code_encode_trial]
        change Code.encode (Value := ℕ) (PublicInput.encode t.input) ++ Code.encode (Value := ℕ) xs = _
        rw [code_list_nat]
      have hpair_code : Code.encode (Value := ℕ) (rawCode, xs) =
          rawCode.length :: (rawCode ++ (xs.length :: xs)) := by
        change Code.encode (Value := ℕ) rawCode ++ Code.encode (Value := ℕ) xs = _
        rw [code_list_nat, code_list_nat]; rfl
      have hlen_t : rawCode.length + xs.length + 1 ≤ inputMetric t := by
        have h := length_le_inputMetric t
        rw [ht_code, List.length_append, List.length_cons] at h
        omega
      have hlen_p : (Code.encode (Value := ℕ) (rawCode, xs)).length ≤ 2 * inputMetric t + 4 := by
        rw [hpair_code, List.length_cons, List.length_append, List.length_cons]; omega
      have hfold : ∀ (ws : List ℕ) (a : ℕ), a ≤ 2 * inputMetric t + 4 →
          (∀ w ∈ ws, w ≤ 2 * inputMetric t + 4) → ws.foldr max a ≤ 2 * inputMetric t + 4 := by
        intro ws a ha hw
        induction ws with
        | nil => exact ha
        | cons w ws ih =>
          simp only [List.foldr_cons]
          exact max_le (hw w List.mem_cons_self)
            (ih (fun u hu => hw u (List.mem_cons_of_mem _ hu)))
      unfold inputMetric
      apply hfold _ _ hlen_p
      intro w hw
      rw [hpair_code] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · omega
      · have hmt : w ≤ inputMetric t := le_inputMetric t (by rw [ht_code]; exact hw')
        omega
    have hcost_growth : ∃ C d : ℕ, ∀ t : Trial α r,
        reg.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode t.input),
          (List.ofFn t.bits).map Fin.val) ≤ C * (inputMetric t + 2) ^ d := by
      refine ⟨Cg * 3 ^ dg, dg, fun t => ?_⟩
      have h1 := hCg (Code.encode (Value := ℕ) (PublicInput.encode t.input),
        (List.ofFn t.bits).map Fin.val)
      have h2 := hmetric_le t
      have h3 : inputMetric (Code.encode (Value := ℕ) (PublicInput.encode t.input),
          (List.ofFn t.bits).map Fin.val) + 2 ≤ 3 * (inputMetric t + 2) := by omega
      calc
        _ ≤ Cg * (3 * (inputMetric t + 2)) ^ dg := h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _))
        _ = Cg * 3 ^ dg * (inputMetric t + 2) ^ dg := by rw [mul_pow]; ring
    have hgrowth : ∃ C d : ℕ, ∀ t : Trial α r, Wcap t + fac * B t ≤ C * (inputMetric t + 2) ^ d := by
      obtain ⟨C1, d1, h1⟩ := hcost_growth
      have hW0_g : Growth W0 := by
        refine ⟨⟨8 + 1 + reg.limit + 40, 1, fun t => ?_⟩⟩
        have hlen := length_le_inputMetric t
        have ht_code : Code.encode (Value := ℕ) t =
            Code.encode (Value := ℕ) (PublicInput.encode t.input) ++
            (((List.ofFn t.bits).map Fin.val).length :: (List.ofFn t.bits).map Fin.val) := by
          rw [code_encode_trial]
          change Code.encode (Value := ℕ) (PublicInput.encode t.input) ++
            Code.encode (Value := ℕ) ((List.ofFn t.bits).map Fin.val) = _
          rw [code_list_nat]
        rw [ht_code, List.length_append, List.length_cons] at hlen
        dsimp only [W0]
        rw [pow_one]
        nlinarith
      have hcost_g : Growth (fun t : Trial α r =>
          reg.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode t.input),
            (List.ofFn t.bits).map Fin.val)) := ⟨⟨C1, d1, h1⟩⟩
      have hB_g : Growth B := by
        have hlen_g : Growth (fun t : Trial α r =>
            (Code.encode (Value := ℕ) (PublicInput.encode t.input)).length +
            ((List.ofFn t.bits).map Fin.val).length + 1) := by
          refine ⟨⟨2, 1, fun t => ?_⟩⟩
          have hlen := length_le_inputMetric t
          have ht_code : Code.encode (Value := ℕ) t =
              Code.encode (Value := ℕ) (PublicInput.encode t.input) ++
              (((List.ofFn t.bits).map Fin.val).length :: (List.ofFn t.bits).map Fin.val) := by
            rw [code_encode_trial]
            change Code.encode (Value := ℕ) (PublicInput.encode t.input) ++
              Code.encode (Value := ℕ) ((List.ofFn t.bits).map Fin.val) = _
            rw [code_list_nat]
          rw [ht_code, List.length_append, List.length_cons] at hlen
          rw [pow_one]; omega
        haveI := hlen_g; haveI := hcost_g
        have hBeq : B = fun t => ((Code.encode (Value := ℕ) (PublicInput.encode t.input)).length +
            ((List.ofFn t.bits).map Fin.val).length + 1) +
            reg.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode t.input),
              (List.ofFn t.bits).map Fin.val) := by funext t; dsimp only [B]; omega
        rw [hBeq]
        exact Growth.add
      haveI := hW0_g; haveI := hcost_g; haveI := hB_g
      have hEv : Growth (fun t : Trial α r => c.range.eval (W0 t)
          (reg.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode t.input),
            (List.ofFn t.bits).map Fin.val))) := c.range.small hW0_g hcost_g
      haveI := hEv
      have hWcap_g : Growth Wcap := by unfold Wcap; infer_instance
      haveI := hWcap_g
      exact Growth.combine (f := Wcap) (g := fun t => fac * B t)
    refine ⟨trialProg_wf reg, Wcap, fun t => fac * B t, fac, fun t => by dsimp only [Wcap]; omega,
      hgrowth, ?_, fun _ => le_rfl⟩
    intro t
    let rawCode := Code.encode (Value := ℕ) (PublicInput.encode t.input)
    let xs := (List.ofFn t.bits).map Fin.val
    have ht_code : Code.encode (Value := ℕ) t = Code.encode (Value := ℕ) (PublicInput.encode t.input, xs) := rfl
    have hvals_sec : ∀ v ∈ rawCode, v < W0 t := fun v hv => by
      have hm : v ≤ inputMetric t := le_inputMetric t (by
        rw [ht_code]
        change v ∈ rawCode ++ Code.encode (Value := ℕ) xs
        exact List.mem_append_left _ hv)
      dsimp only [W0]; omega
    have hvals_xs : ∀ v ∈ xs, v < W0 t := fun v hv => by
      have hm : v ≤ inputMetric t := le_inputMetric t (by
        rw [ht_code]
        change v ∈ rawCode ++ Code.encode (Value := ℕ) xs
        rw [code_list_nat]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hv))
      dsimp only [W0]; omega
    have hW0_le_Wcap : W0 t ≤ Wcap t :=
      (c.range.covers (W0 t) (reg.plan.cost (rawCode, xs))).trans (by dsimp only [Wcap, rawCode, xs]; omega)
    have hWcap_gt : 1 < Wcap t := by dsimp only [Wcap]; omega
    obtain ⟨tLoad, kLoad, hexLoad, hkLoad, hhLoad, hviewLoad, hresLoad⟩ :=
      loadSectionsAndBits_exec (W := W0 t) (limit := reg.limit) (PublicInput.encode t.input) xs
        rawCode rfl (by dsimp only [W0]; omega) (by dsimp only [W0]; omega)
        (by dsimp only [W0, rawCode, xs]; omega) hvals_sec hvals_xs
    obtain ⟨y, steps, run, rfl, hsteps⟩ := reg.plan.correct (rawCode, xs)
    obtain ⟨mid, j, hc, endState, work⟩ := c.sound run hresLoad
    have hle := c.range.mono (le_refl (W0 t)) hsteps
    have hOut := endState.widen hle
    have hblank : { mid with outStream := [] } = mid := by rw [← hOut.output]
    obtain ⟨u, kW, hw, writeCost, iu, ou, last⟩ :=
      output.sound (x := f (rawCode, xs)) (st := mid) (by rw [hblank]; exact hOut)
    have hwrite := Run.direct hw
      (show mid.heap.length = count (A := Output) by rw [hOut.heap, blocks])
      (show u.heap.length = count (A := Output) by rw [show u.heap = arrays (f (rawCode, xs)) from last.heap, blocks])
    have hbody := (hc.widen hle).seq hwrite
    have hheap_mid : heapWords mid.heap ≤ rawCode.length + xs.length + 2 + j := by
      have hw1 := hc.words
      have hinit_w : heapWords [rawCode.toArray, xs.toArray] = rawCode.length + xs.length + 2 := by
        simp [heapWords]; omega
      simpa only [hinit_w] using hw1
    have htotal_body : j + overhead (count (A := Output)) (count (A := Output)) * kW ≤
        (c.factor + facOut * (c.factor + 4)) * B t := by
      have hj : j ≤ c.factor * B t :=
        work.trans (Nat.mul_le_mul_left _ (hsteps.trans (by dsimp only [B, rawCode, xs]; omega)))
      have hkw : kW ≤ output.factor * ((rawCode.length + xs.length + 2 + j) + 1) :=
        writeCost.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hheap_mid 1))
      have h1 : overhead (count (A := Output)) (count (A := Output)) * kW ≤
          facOut * ((c.factor + 4) * B t) := by
        dsimp only [facOut]
        rw [Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        refine hkw.trans (Nat.mul_le_mul_left _ ?_)
        have hrx : rawCode.length + xs.length + 1 ≤ B t := by dsimp only [B, rawCode, xs]; omega
        have hB1 : 1 ≤ B t := by dsimp only [B, rawCode, xs]; omega
        calc
          rawCode.length + xs.length + 2 + j + 1 = (rawCode.length + xs.length + 1) + 2 + j := by omega
          _ ≤ B t + 2 * B t + c.factor * B t := by omega
          _ ≤ (c.factor + 4) * B t := by
            have : (c.factor + 4) * B t = c.factor * B t + 4 * B t := by ring
            omega
      have h2 : c.factor * B t + facOut * ((c.factor + 4) * B t) =
          (c.factor + facOut * (c.factor + 4)) * B t := by ring
      omega
    have hroom : tLoad.heap.length + (j + overhead (count (A := Output)) (count (A := Output)) * kW) <
        Wcap t := by
      dsimp only [Wcap, fac]
      have : rawCode.length + 3 ≤ B t + 2 := by dsimp only [B, rawCode, xs]; omega
      have hsum : (65 + c.factor + facOut * (c.factor + 4)) * B t =
          65 * B t + (c.factor + facOut * (c.factor + 4)) * B t := by ring
      omega
    obtain ⟨v, l, execBody, viewBody, _, costBody⟩ :=
      hbody.exec hWcap_gt (by dsimp only [Wcap, rawCode, xs]; omega) hviewLoad hroom
    have hexLoadW : Exec [] (Wcap t) loadSectionsAndBits
        ⟨Env.empty, [], Code.encode (Value := ℕ) t, []⟩ tLoad kLoad :=
      widen_exec hexLoad hW0_le_Wcap
    refine ⟨f (rawCode, xs), v, kLoad + l, Exec.seq hexLoadW execBody, ?_, ?_, ?_, rfl⟩
    · change kLoad + l ≤ fac * B t
      have hkl : kLoad ≤ 65 * B t := hkLoad.trans (Nat.mul_le_mul_left _ (by dsimp only [B, rawCode, xs]; omega))
      have hsum : fac * B t = 65 * B t + (c.factor + facOut * (c.factor + 4)) * B t := by
        dsimp only [fac]; ring
      omega
    · exact viewBody.input.trans (iu.trans hOut.input)
    · rw [viewBody.output, ou, hOut.output, List.nil_append]; rfl
  obtain ⟨C, pc, inst, width, prog, scale, hs, ht⟩ := hcert.word (wordArithmetic_supported _)
  let m : TDAlgorithm Instruction pc (Trial α r) Output :=
    ⟨width, prog, fun x => scale * TDMachine.logInputSize x⟩
  refine ⟨C, pc, inst, scale, m, fun _ => le_rfl, fun t => ?_, fun t => ht t⟩
  obtain ⟨y, hy, heq⟩ := hs t
  change y = _ at heq
  subst heq
  exact hy

end BlockFlow.Word.Program.CoreRawLoader

