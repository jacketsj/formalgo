import MachineKit.VerifiedWord
import MachineKit.MobileEntry
import MachineKit.WordOutputTime
import Engine.WordMetric
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.WordConsumer

/-!
# Flat stream loader and publisher for `PublicInput` trials

Any public input family `[PublicInput α]` encodes a trial `t : Trial α r` as
`Code.encode (PublicInput.encode t.input) ++ Code.encode ((List.ofFn t.bits).map Fin.val)`
where `PublicInput.encode t.input : List (List (List ℕ))` is a triple-nested length-prefixed
table of natural numbers.

This module provides:
1. `loadRawTrialStmt`: a linear-time `AlgoIR` front loader that streams any
   `List (List (List ℕ))` into a flat `Array ℕ` (using a doubling buffer and exact final copy)
   and the trailing `List ℕ` random bits into a second `Array ℕ`, establishing a valid
   `Handles.View 2` for `(Code.encode tables, bits) : List ℕ × List ℕ`.
2. `publishPublicRegion`: compiles any `VerifiedRegion (f : List ℕ × List ℕ → Output)`
   into a `TDAlgorithm` on `Trial α bits.eval` running in `O(R.plan.cost + raw.length + bits.length + 1)`.
3. `witnessOfPublicRegion`: packages soundness, bad-tape coverage, failure probability,
   near-linear time, and logarithmic word width into a `Word.Witness`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.High.RawLoader

open Engine Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Control.Handles
open MachineKit.Portable Formalgo.Algorithms.BlockConvexFlow.Word

/-! ## 1. Scratch variable layout (all `≡ 2 (mod 4)`, disjoint from `reg`, `ptr`, `gap`) -/

private abbrev vBlk : Var := 2
private abbrev vCap : Var := 6
private abbrev vLen : Var := 10
private abbrev vVal : Var := 14
private abbrev vNew : Var := 18
private abbrev vCopy : Var := 22
private abbrev vTmp : Var := 26
private abbrev vS : Var := 30
private abbrev vI : Var := 34
private abbrev vR : Var := 38
private abbrev vJ : Var := 42
private abbrev vC : Var := 46
private abbrev vK : Var := 50
private abbrev vFinal0 : Var := 54
private abbrev vBitsLen : Var := 58
private abbrev vBitsBlk : Var := 62
private abbrev vBitsIdx : Var := 66
private abbrev vBitsVal : Var := 70

/-! ## 2. Copy loop and dynamic-buffer push statement -/

/-- Copy `count` entries from block `src` to block `dst` using index `vCopy` and temp `vTmp`. -/
private def copyLoopStmt (src dst : Var) (count : Var) : Stmt :=
  .seq (.setVar vCopy (.lit 0))
    (.whileLoop (.bin .less (.var vCopy) (.var count))
      (.seq (.load vTmp (.var src) (.var vCopy))
        (.seq (.store (.var dst) (.var vCopy) (.var vTmp))
          (.setVar vCopy (.bin .add (.var vCopy) (.lit 1))))))

/-- Append `vVal` to the dynamic buffer `(vBlk, vCap, vLen)`, doubling capacity when full. -/
private def pushStmt : Stmt :=
  .seq
    (.ifThenElse (.bin .eq (.var vLen) (.var vCap))
      (.seq (.alloc vNew (.bin .add (.var vCap) (.var vCap)) (.lit 0))
        (.seq (copyLoopStmt vBlk vNew vLen)
          (.seq (.setVar vBlk (.var vNew))
            (.setVar vCap (.bin .add (.var vCap) (.var vCap))))))
      .skip)
    (.seq (.store (.var vBlk) (.var vLen) (.var vVal))
      (.setVar vLen (.bin .add (.var vLen) (.lit 1))))

/-- Stream one `List ℕ` row: read `C`, push `C`, then read & push `C` words. -/
private def readRowStmt : Stmt :=
  .seq (.readIn vC)
    (.seq (.setVar vVal (.var vC))
      (.seq pushStmt
        (.seq (.setVar vK (.lit 0))
          (.whileLoop (.bin .less (.var vK) (.var vC))
            (.seq (.readIn vVal)
              (.seq pushStmt
                (.setVar vK (.bin .add (.var vK) (.lit 1)))))))))

/-- Stream one `List (List ℕ)` table: read `R`, push `R`, then stream `R` rows. -/
private def readTableStmt : Stmt :=
  .seq (.readIn vR)
    (.seq (.setVar vVal (.var vR))
      (.seq pushStmt
        (.seq (.setVar vJ (.lit 0))
          (.whileLoop (.bin .less (.var vJ) (.var vR))
            (.seq readRowStmt
              (.setVar vJ (.bin .add (.var vJ) (.lit 1))))))))

/-- Stream one `List (List (List ℕ))` into `(vBlk, vCap, vLen)`. -/
private def readTablesStmt : Stmt :=
  .seq (.alloc vBlk (.lit 1) (.lit 0))
    (.seq (.setVar vCap (.lit 1))
      (.seq (.setVar vLen (.lit 0))
        (.seq (.readIn vS)
          (.seq (.setVar vVal (.var vS))
            (.seq pushStmt
              (.seq (.setVar vI (.lit 0))
                (.whileLoop (.bin .less (.var vI) (.var vS))
                  (.seq readTableStmt
                    (.setVar vI (.bin .add (.var vI) (.lit 1)))))))))))

/-- Read a trailing `List ℕ` into `(vBitsLen, vBitsBlk)`. -/
private def readBitsStmt : Stmt :=
  .seq (.readIn vBitsLen)
    (.seq (.alloc vBitsBlk (.var vBitsLen) (.lit 0))
      (.seq (.setVar vBitsIdx (.lit 0))
        (.whileLoop (.bin .less (.var vBitsIdx) (.var vBitsLen))
          (.seq (.readIn vBitsVal)
            (.seq (.store (.var vBitsBlk) (.var vBitsIdx) (.var vBitsVal))
              (.setVar vBitsIdx (.bin .add (.var vBitsIdx) (.lit 1))))))))

/-- Full front loader: streams `(tables : List (List (List ℕ)), bits : List ℕ)` from `inStream`,
copies `Code.encode tables` to an exact-sized array at `ptr 0`, reads `bits` into `ptr 1`,
and installs `reg 0`, `reg 1`, `ptr 0`, `ptr 1`, `gap` for `Handles.View 2`. -/
def loadRawTrialStmt : Stmt :=
  .seq readTablesStmt
    (.seq (.alloc vFinal0 (.var vLen) (.lit 0))
      (.seq (copyLoopStmt vBlk vFinal0 vLen)
        (.seq readBitsStmt
          (.seq (.setVar (reg 0) (.var vLen))
            (.seq (.setVar (reg 1) (.var vBitsLen))
              (.seq (.setVar (ptr 0) (.var vFinal0))
                (.seq (.setVar (ptr 1) (.var vBitsBlk))
                  (.setVar gap (.var vFinal0)))))))))

theorem loadRawTrialStmt_wf : loadRawTrialStmt.wfCalls [] := by
  simp [loadRawTrialStmt, readTablesStmt, readTableStmt, readRowStmt, readBitsStmt,
    copyLoopStmt, pushStmt, Stmt.wfCalls]

/-! ## 3. Operational invariants and execution proofs -/

/-- State invariant for the dynamic doubling buffer holding `done : List ℕ`. -/
private structure BufInv (W : ℕ) (done : List ℕ) (st : State) : Prop where
  blk_lt : st.env vBlk < st.heap.length
  cap_pos : 1 ≤ st.env vCap
  len_eq : st.env vLen = done.length
  len_le_cap : done.length ≤ st.env vCap
  cap_le_two : st.env vCap ≤ 2 * done.length + 1
  heap_le_cap : st.heap.length ≤ st.env vCap
  arr_eq : st.heap[st.env vBlk]? =
    some (done ++ List.replicate (st.env vCap - done.length) 0).toArray
  vals_lt : ∀ v ∈ done, v < W
  no_clobber : ∀ i, i % 4 ≠ 2 → st.env i = 0

private theorem BufInv.set_other {W : ℕ} {done : List ℕ} {st : State}
    (h : BufInv W done st) (x : Var) (v : ℕ) (hxmod : x % 4 = 2)
    (h1 : x ≠ vBlk) (h2 : x ≠ vCap) (h3 : x ≠ vLen) (in' : List ℕ) :
    BufInv W done { st with env := st.env.set x v, inStream := in' } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h.vals_lt, ?_⟩
  · simpa [Env.set_ne _ _ (Ne.symm h1)] using h.blk_lt
  · simpa [Env.set_ne _ _ (Ne.symm h2)] using h.cap_pos
  · simpa [Env.set_ne _ _ (Ne.symm h3)] using h.len_eq
  · simpa [Env.set_ne _ _ (Ne.symm h2)] using h.len_le_cap
  · simpa [Env.set_ne _ _ (Ne.symm h2)] using h.cap_le_two
  · simpa [Env.set_ne _ _ (Ne.symm h2)] using h.heap_le_cap
  · simpa [Env.set_ne _ _ (Ne.symm h1), Env.set_ne _ _ (Ne.symm h2)] using h.arr_eq
  · intro i hi
    have hix : i ≠ x := fun h => hi (h ▸ hxmod)
    simpa [Env.set_ne _ _ hix] using h.no_clobber i hi

private theorem copyLoop_sound {W : ℕ} {src dst count : Var}
    (hsrc_ne : src ≠ vCopy) (hsrc_ne2 : src ≠ vTmp)
    (hdst_ne : dst ≠ vCopy) (hdst_ne2 : dst ≠ vTmp)
    (hcnt_ne : count ≠ vCopy) (hcnt_ne2 : count ≠ vTmp)
    (st : State) (bSrc bDst n : ℕ) (xs restSrc restDst : List ℕ)
    (hw : 1 < W) (hbSrc : st.env src = bSrc) (hbDst : st.env dst = bDst)
    (hcnt : st.env count = n) (hnW : n < W)
    (hbSrcW : bSrc < W) (hbDstW : bDst < W) (hbd_ne : bSrc ≠ bDst)
    (hxs_len : xs.length = n) (hxsW : ∀ v ∈ xs, v < W)
    (hA : st.heap[bSrc]? = some (xs ++ restSrc).toArray)
    (hB : st.heap[bDst]? = some (List.replicate n 0 ++ restDst).toArray) :
    ∃ env', Exec [] W (copyLoopStmt src dst count) st
      { st with
        env := env'
        heap := st.heap.set bDst (xs ++ restDst).toArray }
      (4 * n + 2) ∧
      (∀ i, i ≠ vCopy → i ≠ vTmp → env' i = st.env i) := by
  have hloop : ∀ (r k : ℕ) (hrem : n - k = r) (hk : k ≤ n) (env : Env) (h1 : env src = bSrc)
      (h2 : env dst = bDst) (h3 : env count = n) (h4 : env vCopy = k)
      (hheap : FullHeap)
      (hAs : hheap[bSrc]? = some (xs ++ restSrc).toArray)
      (hBs : hheap[bDst]? = some (xs.take k ++ List.replicate r 0 ++ restDst).toArray),
      ∃ env', Exec [] W
        (.whileLoop (.bin .less (.var vCopy) (.var count))
          (.seq (.load vTmp (.var src) (.var vCopy))
            (.seq (.store (.var dst) (.var vCopy) (.var vTmp))
              (.setVar vCopy (.bin .add (.var vCopy) (.lit 1))))))
        ⟨env, hheap, st.inStream, st.outStream⟩
        ⟨env', hheap.set bDst (xs ++ restDst).toArray, st.inStream, st.outStream⟩
        (4 * r + 1) ∧
        (∀ i, i ≠ vCopy → i ≠ vTmp → env' i = env i) := by
    intro r
    induction r with
    | zero =>
      intro k hrem hk env h1 h2 h3 h4 hheap hAs hBs
      have hkn : k = n := by omega
      subst hkn
      have htake : xs.take k = xs := List.take_of_length_le (by omega)
      have hset : hheap.set bDst (xs ++ restDst).toArray = hheap := by
        have hlt : bDst < hheap.length := by
          cases hget : hheap[bDst]? with
          | none => rw [hget] at hBs; cases hBs
          | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        by_cases hib : i = bDst
        · subst hib
          rw [List.getElem_set_self]
          have hget : hheap[i] = (xs.take k ++ List.replicate 0 0 ++ restDst).toArray :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hi2, hBs])
          simp [hget, htake]
        · rw [List.getElem_set_ne (Ne.symm hib)]
      refine ⟨env, ?_, fun _ _ _ => rfl⟩
      rw [hset]
      apply Exec.whileFalse
      simp [evalExpr, evalBinOp, h3, h4, hnW, hw]
    | succ r ih =>
      intro k hrem hk env h1 h2 h3 h4 hheap hAs hBs
      have hklt : k < n := by omega
      have hkW : k < W := lt_trans hklt hnW
      have hk1W : k + 1 < W := by omega
      have hkx : k < xs.length := by omega
      set aSrc := (xs ++ restSrc).toArray
      set aDst := (xs.take k ++ List.replicate (r + 1) 0 ++ restDst).toArray
      have hiSrc : k < aSrc.size := by simp [aSrc]; omega
      have hiDst : k < aDst.size := by simp [aDst, List.length_take]; omega
      have haSrc_val : aSrc[k]'hiSrc = xs[k]'hkx := by
        simp [aSrc, List.getElem_append_left hkx]
      have hvalW : aSrc[k]'hiSrc < W := by
        rw [haSrc_val]
        exact hxsW _ (List.getElem_mem hkx)
      let s0 : State := ⟨env, hheap, st.inStream, st.outStream⟩
      let env1 := env.set vTmp (xs[k]'hkx)
      let s1 : State := ⟨env1, hheap, st.inStream, st.outStream⟩
      let aDst' := aDst.set k (xs[k]'hkx) hiDst
      let hheap' := hheap.set bDst aDst'
      let s2 : State := ⟨env1, hheap', st.inStream, st.outStream⟩
      let env2 := env1.set vCopy (k + 1)
      let s3 : State := ⟨env2, hheap', st.inStream, st.outStream⟩
      have hguard : evalExpr W s0.env (.bin .less (.var vCopy) (.var count)) = some 1 := by
        simp [s0, evalExpr, evalBinOp, h3, h4, hkW, hnW, hw, hklt]
      have hload : Exec [] W (.load vTmp (.var src) (.var vCopy)) s0 s1 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var src)
          (idxE := .var vCopy) (b := bSrc) (idx := k) (a := aSrc) s0
          (by simp [s0, evalExpr, h1, hbSrcW])
          (by simp [s0, evalExpr, h4, hkW])
          hAs hiSrc hvalW
        simpa [s1, env1, haSrc_val] using h
      have hstore : Exec [] W (.store (.var dst) (.var vCopy) (.var vTmp)) s1 s2 1 := by
        apply Exec.store (b := bDst) (idx := k) (v := xs[k]'hkx) (a := aDst)
        · simp [s1, env1, evalExpr, Env.set_ne _ _ hdst_ne2, h2, hbDstW]
        · simp [s1, env1, evalExpr, Env.set_ne _ _ (by decide : vCopy ≠ vTmp), h4, hkW]
        · simp [s1, env1, evalExpr, hxsW _ (List.getElem_mem hkx)]
        · exact hBs
      have hinc : Exec [] W (.setVar vCopy (.bin .add (.var vCopy) (.lit 1))) s2 s3 1 := by
        apply Exec.setVar
        simp [s2, env1, evalExpr, evalBinOp, Env.set_ne _ _ (by decide : vCopy ≠ vTmp),
          h4, hkW, hw, hk1W]
      have hbody : Exec [] W _ s0 s3 3 := Exec.seq hload (Exec.seq hstore hinc)
      have haDst'_eq : aDst' = (xs.take (k + 1) ++ List.replicate r 0 ++ restDst).toArray := by
        apply Array.ext'
        simp only [aDst', aDst, Array.toList_set]
        have hlen_take : (xs.take k).length = k := List.length_take_of_le (by omega)
        rw [List.replicate_succ, List.take_succ_eq_append_getElem hkx]
        simp only [List.append_assoc, List.cons_append]
        rw [List.set_append_right _ _ (by omega : (xs.take k).length ≤ k), hlen_take, Nat.sub_self,
          List.set_cons_zero]
        simp [List.append_assoc]
      have hbDst_lt : bDst < hheap.length := by
        cases hget : hheap[bDst]? with
        | none => rw [hget] at hBs; cases hBs
        | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
      have hAs' : hheap'[bSrc]? = some (xs ++ restSrc).toArray := by
        simp [hheap', List.getElem?_set_ne (Ne.symm hbd_ne), hAs, aSrc]
      have hBs' : hheap'[bDst]? = some (xs.take (k + 1) ++ List.replicate r 0 ++ restDst).toArray := by
        simp [hheap', List.getElem?_set_self hbDst_lt, haDst'_eq]
      obtain ⟨env', hrec, hkeep⟩ := ih (k + 1) (by omega) (by omega) env2
        (by simp [env2, env1, Env.set_ne _ _ hsrc_ne, Env.set_ne _ _ hsrc_ne2, h1])
        (by simp [env2, env1, Env.set_ne _ _ hdst_ne, Env.set_ne _ _ hdst_ne2, h2])
        (by simp [env2, env1, Env.set_ne _ _ hcnt_ne, Env.set_ne _ _ hcnt_ne2, h3])
        (by simp [env2])
        hheap' hAs' hBs'
      have hset_eq : hheap'.set bDst (xs ++ restDst).toArray = hheap.set bDst (xs ++ restDst).toArray := by
        simp [hheap']
      rw [hset_eq] at hrec
      have hrun := Exec.whileTrue hguard (by decide) hbody hrec
      refine ⟨env', ?_, fun i hi1 hi2 => ?_⟩
      · simpa [show 1 + 3 + (4 * r + 1) = 4 * (r + 1) + 1 by omega] using hrun
      · rw [hkeep i hi1 hi2]
        simp [env2, env1, Env.set_ne _ _ hi1, Env.set_ne _ _ hi2]
  have hinit : Exec [] W (.setVar vCopy (.lit 0)) st { st with env := st.env.set vCopy 0 } 1 := by
    apply Exec.setVar
    simp [evalExpr, show 0 < W by omega]
  obtain ⟨env', hrec, hkeep⟩ := hloop n 0 (Nat.sub_zero n) (Nat.zero_le n) (st.env.set vCopy 0)
    (by simp [Env.set_ne _ _ hsrc_ne, hbSrc])
    (by simp [Env.set_ne _ _ hdst_ne, hbDst])
    (by simp [Env.set_ne _ _ hcnt_ne, hcnt])
    (by simp)
    st.heap hA (by simpa using hB)
  have htot := Exec.seq hinit hrec
  refine ⟨env', ?_, fun i hi1 hi2 => ?_⟩
  · have hsteps : 1 + (4 * n + 1) = 4 * n + 2 := by omega
    rw [← hsteps]
    exact htot
  · rw [hkeep i hi1 hi2]
    exact Env.set_ne _ _ hi1

private theorem push_sound {W : ℕ} {done : List ℕ} {st : State} {v : ℕ}
    (hinv : BufInv W done st)
    (hw : 1 < W) (hv : st.env vVal = v) (hvW : v < W)
    (hroom : 4 * (done.length + 1) + 2 < W) :
    ∃ st' steps, Exec [] W pushStmt st st' steps ∧
      BufInv W (done ++ [v]) st' ∧
      st.env vCap ≤ st'.env vCap ∧
      st'.inStream = st.inStream ∧ st'.outStream = st.outStream ∧
      (∀ i, i ≠ vBlk → i ≠ vCap → i ≠ vLen → i ≠ vNew → i ≠ vCopy → i ≠ vTmp →
        st'.env i = st.env i) ∧
      steps ≤ 4 + 13 * (st'.env vCap - st.env vCap) := by
  set b := st.env vBlk
  set cap := st.env vCap
  set n := done.length
  have hcap_eq : st.env vCap = cap := rfl
  have hblk_eq : st.env vBlk = b := rfl
  have hlen : st.env vLen = n := hinv.len_eq
  have hcap_le : cap ≤ 2 * n + 1 := hinv.cap_le_two
  have hcapW : cap < W := by omega
  have h2capW : cap + cap < W := by omega
  have hnW : n < W := by omega
  have hn1W : n + 1 < W := by omega
  have hbW : b < W := lt_of_lt_of_le hinv.blk_lt (hinv.heap_le_cap.trans hcapW.le)
  have hheapW : st.heap.length < W := lt_of_le_of_lt hinv.heap_le_cap hcapW
  by_cases hfull : n = cap
  · have hcond : evalExpr W st.env (.bin .eq (.var vLen) (.var vCap)) = some 1 := by
      simp [evalExpr, evalBinOp, hlen, hcap_eq, hnW, hcapW, hw, hfull]
    let bNew := st.heap.length
    have hbNewW : bNew < W := hheapW
    have hbd_ne : b ≠ bNew := Nat.ne_of_lt hinv.blk_lt
    let s1 : State :=
      { st with
        env := st.env.set vNew bNew
        heap := st.heap ++ [Array.replicate (cap + cap) 0] }
    have halloc : Exec [] W (.alloc vNew (.bin .add (.var vCap) (.var vCap)) (.lit 0)) st s1
        (cap + cap + 1) := by
      apply Exec.alloc
      · simp [evalExpr, evalBinOp, hcap_eq, hcapW, h2capW]
      · simp [evalExpr, show 0 < W by omega]
      · exact hheapW
    have hA1 : s1.heap[b]? = some (done ++ []).toArray := by
      have h1 : s1.heap[b]? = st.heap[b]? := List.getElem?_append_left hinv.blk_lt
      rw [h1, hinv.arr_eq]
      have hsub0 : st.env vCap - done.length = 0 := by omega
      simp [hsub0]
    have hB1 : s1.heap[bNew]? = some (List.replicate n 0 ++ List.replicate cap 0).toArray := by
      have h1 : s1.heap[bNew]? = some (Array.replicate (cap + cap) 0) := by
        simp [s1, bNew]
      rw [h1]
      congr 1
      apply Array.ext'
      simp only [Array.toList_replicate, hfull, List.replicate_add]
    obtain ⟨env2, hcopy, hkeep2⟩ := copyLoop_sound (src := vBlk) (dst := vNew) (count := vLen)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s1 b bNew n done [] (List.replicate cap 0) hw
      (by simp [s1, Env.set_ne _ _ (by decide : vBlk ≠ vNew), show st.env vBlk = b from rfl])
      (by simp [s1])
      (by simp [s1, Env.set_ne _ _ (by decide : vLen ≠ vNew), hlen])
      hnW hbW hbNewW hbd_ne rfl hinv.vals_lt hA1 hB1
    let heap2 := s1.heap.set bNew (done ++ List.replicate cap 0).toArray
    let s2 : State := { s1 with env := env2, heap := heap2 }
    have henv2_new : env2 vNew = bNew := by
      rw [hkeep2 vNew (by decide) (by decide)]; simp [s1]
    have henv2_cap : env2 vCap = cap := by
      rw [hkeep2 vCap (by decide) (by decide)]; simp [s1, Env.set_ne _ _ (by decide : vCap ≠ vNew), show st.env vCap = cap from rfl]
    have henv2_len : env2 vLen = n := by
      rw [hkeep2 vLen (by decide) (by decide)]; simp [s1, Env.set_ne _ _ (by decide : vLen ≠ vNew), hlen]
    have henv2_val : env2 vVal = v := by
      rw [hkeep2 vVal (by decide) (by decide)]; simp [s1, Env.set_ne _ _ (by decide : vVal ≠ vNew), hv]
    let env3 := env2.set vBlk bNew
    let s3 : State := { s2 with env := env3 }
    have hsetBlk : Exec [] W (.setVar vBlk (.var vNew)) s2 s3 1 := by
      apply Exec.setVar
      simp [s2, evalExpr, henv2_new, hbNewW]
    let env4 := env3.set vCap (cap + cap)
    let s4 : State := { s3 with env := env4 }
    have hsetCap : Exec [] W (.setVar vCap (.bin .add (.var vCap) (.var vCap))) s3 s4 1 := by
      apply Exec.setVar
      simp [s3, env3, evalExpr, evalBinOp, Env.set_ne _ _ (by decide : vCap ≠ vBlk),
        henv2_cap, hcapW, h2capW]
    have hif : Exec [] W
        (.ifThenElse (.bin .eq (.var vLen) (.var vCap))
          (.seq (.alloc vNew (.bin .add (.var vCap) (.var vCap)) (.lit 0))
            (.seq (copyLoopStmt vBlk vNew vLen)
              (.seq (.setVar vBlk (.var vNew))
                (.setVar vCap (.bin .add (.var vCap) (.var vCap))))))
          .skip) st s4 ((cap + cap + 1 + (4 * n + 2 + (1 + 1))) + 1) :=
      Exec.ifTrue hcond (by decide) (Exec.seq halloc (Exec.seq hcopy (Exec.seq hsetBlk hsetCap)))
    have hbNew_lt : bNew < s1.heap.length := by simp [s1, bNew]
    set aNew := (done ++ List.replicate cap 0).toArray
    have hheap2_new : heap2[bNew]? = some aNew := by
      simp [heap2, List.getElem?_set_self hbNew_lt, aNew]
    have hcap_pos : 1 ≤ cap := hinv.cap_pos
    have hn_eq : done.length = n := rfl
    have hn_lt_aNew : n < aNew.size := by simp [aNew, hn_eq]; omega
    let heap5 := heap2.set bNew (aNew.set n v hn_lt_aNew)
    let s5 : State := { s4 with heap := heap5 }
    have hstore : Exec [] W (.store (.var vBlk) (.var vLen) (.var vVal)) s4 s5 1 := by
      apply Exec.store (b := bNew) (idx := n) (v := v) (a := aNew)
      · simp [s4, env4, env3, evalExpr, Env.set_ne _ _ (by decide : vBlk ≠ vCap), hbNewW]
      · simp [s4, env4, env3, evalExpr, Env.set_ne _ _ (by decide : vLen ≠ vCap),
          Env.set_ne _ _ (by decide : vLen ≠ vBlk), henv2_len, hnW]
      · simp [s4, env4, env3, evalExpr, Env.set_ne _ _ (by decide : vVal ≠ vCap),
          Env.set_ne _ _ (by decide : vVal ≠ vBlk), henv2_val, hvW]
      · exact hheap2_new
    let env6 := env4.set vLen (n + 1)
    let s6 : State := { s5 with env := env6 }
    have hincLen : Exec [] W (.setVar vLen (.bin .add (.var vLen) (.lit 1))) s5 s6 1 := by
      apply Exec.setVar
      simp [s5, s4, env4, env3, evalExpr, evalBinOp, Env.set_ne _ _ (by decide : vLen ≠ vCap),
        Env.set_ne _ _ (by decide : vLen ≠ vBlk), henv2_len, hnW, hw, hn1W]
    have hpush : Exec [] W pushStmt st s6 _ := Exec.seq hif (Exec.seq hstore hincLen)
    have haNew_set : aNew.set n v hn_lt_aNew =
        ((done ++ [v]) ++ List.replicate (cap + cap - (done ++ [v]).length) 0).toArray := by
      apply Array.ext'
      simp only [aNew, Array.toList_set, List.length_append, List.length_singleton, hn_eq]
      have hcap1 : cap = (cap + cap - (n + 1)) + 1 := by omega
      conv_lhs => rw [hcap1, List.replicate_succ]
      rw [List.set_append_right _ _ (by omega : done.length ≤ n), hn_eq, Nat.sub_self,
        List.set_cons_zero]
      simp [List.append_assoc]
    have hs6_blk : s6.env vBlk = bNew := by
      simp [s6, env6, env4, env3, Env.set_ne _ _ (by decide : vBlk ≠ vLen),
        Env.set_ne _ _ (by decide : vBlk ≠ vCap)]
    have hs6_cap : s6.env vCap = cap + cap := by
      simp [s6, env6, env4, Env.set_ne _ _ (by decide : vCap ≠ vLen)]
    have hs6_len : s6.env vLen = (done ++ [v]).length := by
      simp [s6, env6, hn_eq]
    refine ⟨s6, _, hpush, ?_, by rw [hs6_cap]; omega, rfl, rfl, ?_, ?_⟩
    · refine ⟨?_, ?_, hs6_len, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs6_blk]; simp [s6, s5, heap5, heap2, s1, bNew]
      · rw [hs6_cap]; omega
      · simp [hs6_cap, hn_eq]; omega
      · simp [hs6_cap, hn_eq]; omega
      · change heap5.length ≤ s6.env vCap
        rw [hs6_cap]
        simp only [heap5, heap2, s1, List.length_set, List.length_append, List.length_singleton]
        have hh := hinv.heap_le_cap
        rw [hcap_eq] at hh
        omega
      · rw [hs6_blk, hs6_cap]
        change heap5[bNew]? = _
        have hlen2 : bNew < heap2.length := by simp [heap2, s1, bNew]
        simp only [heap5, List.getElem?_set_self hlen2, haNew_set]
      · intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact hinv.vals_lt u h1
        · exact (List.mem_singleton.mp h2) ▸ hvW
      · intro i hi
        have hne : i ≠ vBlk ∧ i ≠ vCap ∧ i ≠ vLen ∧ i ≠ vNew ∧ i ≠ vCopy ∧ i ≠ vTmp := by
          refine ⟨fun h => hi (h ▸ by decide), fun h => hi (h ▸ by decide),
            fun h => hi (h ▸ by decide), fun h => hi (h ▸ by decide),
            fun h => hi (h ▸ by decide), fun h => hi (h ▸ by decide)⟩
        simp only [s6, env6, env4, env3, Env.set_ne _ _ hne.2.2.1, Env.set_ne _ _ hne.2.1,
          Env.set_ne _ _ hne.1]
        rw [hkeep2 i hne.2.2.2.2.1 hne.2.2.2.2.2]
        simp only [s1, Env.set_ne _ _ hne.2.2.2.1]
        exact hinv.no_clobber i hi
    · intro i h1 h2 h3 h4 h5 h6
      simp only [s6, env6, env4, env3, Env.set_ne _ _ h3, Env.set_ne _ _ h2, Env.set_ne _ _ h1]
      rw [hkeep2 i h5 h6]
      simp [s1, Env.set_ne _ _ h4]
    · rw [hs6_cap]
      omega
  · have hnlt : n < cap := lt_of_le_of_ne hinv.len_le_cap hfull
    have hn_eq : done.length = n := rfl
    have hcond : evalExpr W st.env (.bin .eq (.var vLen) (.var vCap)) = some 0 := by
      simp [evalExpr, evalBinOp, hlen, hcap_eq, hnW, hcapW, hw, hfull]
    have hif : Exec [] W
        (.ifThenElse (.bin .eq (.var vLen) (.var vCap))
          (.seq (.alloc vNew (.bin .add (.var vCap) (.var vCap)) (.lit 0))
            (.seq (copyLoopStmt vBlk vNew vLen)
              (.seq (.setVar vBlk (.var vNew))
                (.setVar vCap (.bin .add (.var vCap) (.var vCap))))))
          .skip) st st (1 + 1) := Exec.ifFalse hcond (Exec.skip st)
    set a := (done ++ List.replicate (cap - n) 0).toArray
    have hn_lt_a : n < a.size := by simp [a, hn_eq]; omega
    let heap1 := st.heap.set b (a.set n v hn_lt_a)
    let s1 : State := { st with heap := heap1 }
    have hstore : Exec [] W (.store (.var vBlk) (.var vLen) (.var vVal)) st s1 1 := by
      apply Exec.store (b := b) (idx := n) (v := v) (a := a)
      · simp [evalExpr, hbW, hblk_eq]
      · simp [evalExpr, hlen, hnW]
      · simp [evalExpr, hv, hvW]
      · exact hinv.arr_eq
    let s2 : State := { s1 with env := st.env.set vLen (n + 1) }
    have hincLen : Exec [] W (.setVar vLen (.bin .add (.var vLen) (.lit 1))) s1 s2 1 := by
      apply Exec.setVar
      simp [s1, evalExpr, evalBinOp, hlen, hnW, hw, hn1W]
    have hpush : Exec [] W pushStmt st s2 _ := Exec.seq hif (Exec.seq hstore hincLen)
    have ha_set : a.set n v hn_lt_a =
        ((done ++ [v]) ++ List.replicate (cap - (done ++ [v]).length) 0).toArray := by
      apply Array.ext'
      simp only [a, Array.toList_set, List.length_append, List.length_singleton, hn_eq]
      have hsub : cap - n = (cap - (n + 1)) + 1 := by omega
      conv_lhs => rw [hsub, List.replicate_succ]
      rw [List.set_append_right _ _ (by omega : done.length ≤ n), hn_eq, Nat.sub_self,
        List.set_cons_zero]
      simp [List.append_assoc]
    have hs2_cap : s2.env vCap = cap := by simp [s2, Env.set_ne _ _ (by decide : vCap ≠ vLen), hcap_eq]
    refine ⟨s2, _, hpush, ?_, by rw [hs2_cap], rfl, rfl, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [s2, s1, heap1, Env.set_ne _ _ (by decide : vBlk ≠ vLen), hinv.blk_lt]
      · simp [s2, Env.set_ne _ _ (by decide : vCap ≠ vLen), hinv.cap_pos]
      · simp [s2, hn_eq]
      · simp [s2, Env.set_ne _ _ (by decide : vCap ≠ vLen), hcap_eq, hn_eq]; omega
      · simp [s2, Env.set_ne _ _ (by decide : vCap ≠ vLen), hcap_eq, hn_eq]; omega
      · simp [s2, s1, heap1, Env.set_ne _ _ (by decide : vCap ≠ vLen), hinv.heap_le_cap]
      · simp only [s2, s1, heap1, Env.set_ne _ _ (by decide : vBlk ≠ vLen),
          Env.set_ne _ _ (by decide : vCap ≠ vLen)]
        rw [hblk_eq, hcap_eq, List.getElem?_set_self hinv.blk_lt, ha_set]
      · intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact hinv.vals_lt u h1
        · exact (List.mem_singleton.mp h2) ▸ hvW
      · intro i hi
        have hne : i ≠ vLen := fun h => hi (h ▸ by decide)
        simp [s2, Env.set_ne _ _ hne, hinv.no_clobber i hi]
    · intro i _ _ h3 _ _ _
      simp [s2, Env.set_ne _ _ h3]
    · rw [hs2_cap]
      omega

private theorem encode_list_nat (xs : List ℕ) :
    Code.encode (Value := ℕ) xs = xs.length :: xs := by
  change xs.length :: xs.flatMap (fun n => [n]) = _
  simp

private theorem readRow_sound {W : ℕ} {done : List ℕ} {row : List ℕ} {rest : List ℕ} {st : State}
    (hinv : BufInv W done st)
    (hin : st.inStream = Code.encode (Value := ℕ) row ++ rest)
    (hw : 1 < W)
    (hvals : ∀ v ∈ Code.encode (Value := ℕ) row, v < W)
    (hroom : 4 * (done.length + (Code.encode (Value := ℕ) row).length) + 2 < W) :
    ∃ st' steps, Exec [] W readRowStmt st st' steps ∧
      BufInv W (done ++ Code.encode (Value := ℕ) row) st' ∧
      st.env vCap ≤ st'.env vCap ∧
      st'.inStream = rest ∧ st'.outStream = st.outStream ∧
      (∀ i, i ≠ vBlk → i ≠ vCap → i ≠ vLen → i ≠ vVal → i ≠ vNew → i ≠ vCopy →
        i ≠ vTmp → i ≠ vC → i ≠ vK → st'.env i = st.env i) ∧
      steps ≤ 10 * (Code.encode (Value := ℕ) row).length + 13 * (st'.env vCap - st.env vCap) := by
  rw [encode_list_nat] at hin hvals hroom ⊢
  have hlenW : row.length < W := hvals row.length (by simp)
  let s1 : State := { st with env := st.env.set vC row.length, inStream := row ++ rest }
  have hreadC : Exec [] W (.readIn vC) st s1 1 := Exec.readIn st hin hlenW
  let s2 : State := { s1 with env := s1.env.set vVal row.length }
  have hsetVal : Exec [] W (.setVar vVal (.var vC)) s1 s2 1 := by
    apply Exec.setVar; simp [s1, evalExpr, hlenW]
  have hinv2 : BufInv W done s2 :=
    (hinv.set_other vC row.length (by decide) (by decide) (by decide) (by decide) (row ++ rest)).set_other
      vVal row.length (by decide) (by decide) (by decide) (by decide) (row ++ rest)
  obtain ⟨s3, k3, hpush0, hinv3, hcap3, hin3, hout3, hkeep3, hk3⟩ :=
    push_sound hinv2 hw (by simp [s2]) hlenW (by simp at hroom; omega)
  have hs3_C : s3.env vC = row.length := by
    rw [hkeep3 vC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [s2, s1, Env.set_ne _ _ (by decide : vC ≠ vVal)]
  let s4 : State := { s3 with env := s3.env.set vK 0 }
  have hsetK : Exec [] W (.setVar vK (.lit 0)) s3 s4 1 := by
    apply Exec.setVar; simp [evalExpr, show 0 < W by omega]
  have hloop : ∀ (pref todo : List ℕ) (stL : State)
      (hinvL : BufInv W (done ++ [row.length] ++ pref) stL)
      (hC : stL.env vC = row.length)
      (hK : stL.env vK = pref.length)
      (hsum : pref.length + todo.length = row.length)
      (hinL : stL.inStream = todo ++ rest)
      (htodoW : ∀ v ∈ todo, v < W),
      ∃ stF steps, Exec [] W
        (.whileLoop (.bin .less (.var vK) (.var vC))
          (.seq (.readIn vVal) (.seq pushStmt (.setVar vK (.bin .add (.var vK) (.lit 1))))))
        stL stF steps ∧
        BufInv W (done ++ [row.length] ++ (pref ++ todo)) stF ∧
        stL.env vCap ≤ stF.env vCap ∧
        stF.inStream = rest ∧ stF.outStream = stL.outStream ∧
        (∀ i, i ≠ vBlk → i ≠ vCap → i ≠ vLen → i ≠ vVal → i ≠ vNew → i ≠ vCopy →
          i ≠ vTmp → i ≠ vK → stF.env i = stL.env i) ∧
        steps ≤ 8 * todo.length + 13 * (stF.env vCap - stL.env vCap) + 1 := by
    intro pref todo
    induction todo generalizing pref with
    | nil =>
      intro stL hinvL hC hK hsum hinL _
      refine ⟨stL, 1, ?_, by simpa using hinvL, le_rfl, by simpa using hinL, rfl,
        fun _ _ _ _ _ _ _ _ _ => rfl, by omega⟩
      apply Exec.whileFalse
      have hkl : pref.length = row.length := by simp at hsum; omega
      simp [evalExpr, evalBinOp, hC, hK, hkl, hlenW, hw]
    | cons x xs ih =>
      intro stL hinvL hC hK hsum hinL htodoW
      have hklt : pref.length < row.length := by simp at hsum; omega
      have hkW : pref.length < W := lt_trans hklt hlenW
      have hk1W : pref.length + 1 < W := by omega
      have hxW : x < W := htodoW x (by simp)
      have hguard : evalExpr W stL.env (.bin .less (.var vK) (.var vC)) = some 1 := by
        simp [evalExpr, evalBinOp, hC, hK, hkW, hlenW, hw, hklt]
      let u1 : State := { stL with env := stL.env.set vVal x, inStream := xs ++ rest }
      have hread : Exec [] W (.readIn vVal) stL u1 1 := Exec.readIn stL hinL hxW
      have hinv_u1 : BufInv W (done ++ [row.length] ++ pref) u1 :=
        hinvL.set_other vVal x (by decide) (by decide) (by decide) (by decide) (xs ++ rest)
      obtain ⟨u2, kp, hpush, hinv_u2, hcap_u2, hin_u2, hout_u2, hkeep_u2, hkp⟩ :=
        push_sound hinv_u1 hw (by simp [u1]) hxW (by simp at hroom hsum ⊢; omega)
      have hu2_K : u2.env vK = pref.length := by
        rw [hkeep_u2 vK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [u1, Env.set_ne _ _ (by decide : vK ≠ vVal), hK]
      have hu2_C : u2.env vC = row.length := by
        rw [hkeep_u2 vC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [u1, Env.set_ne _ _ (by decide : vC ≠ vVal), hC]
      let u3 : State := { u2 with env := u2.env.set vK (pref.length + 1) }
      have hinc : Exec [] W (.setVar vK (.bin .add (.var vK) (.lit 1))) u2 u3 1 := by
        apply Exec.setVar
        simp [evalExpr, evalBinOp, hu2_K, hkW, hw, hk1W]
      have hbody : Exec [] W _ stL u3 (1 + (kp + 1)) := Exec.seq hread (Exec.seq hpush hinc)
      have hinv_u3 : BufInv W (done ++ [row.length] ++ (pref ++ [x])) u3 := by
        have hlist : done ++ [row.length] ++ pref ++ [x] = done ++ [row.length] ++ (pref ++ [x]) := by
          simp [List.append_assoc]
        rw [← hlist]
        exact hinv_u2.set_other vK (pref.length + 1) (by decide) (by decide) (by decide) (by decide) u2.inStream
      obtain ⟨stF, kr, hrec, hinvF, hcapF, hinF, houtF, hkeepF, hkr⟩ :=
        ih (pref ++ [x]) u3 hinv_u3
          (by simp [u3, Env.set_ne _ _ (by decide : vC ≠ vK), hu2_C])
          (by simp [u3])
          (by simp at hsum ⊢; omega)
          hin_u2
          (fun v hv => htodoW v (List.mem_cons_of_mem _ hv))
      have hcap_u1 : u1.env vCap = stL.env vCap := by simp [u1, Env.set_ne _ _ (by decide : vCap ≠ vVal)]
      have hcap_u3 : u3.env vCap = u2.env vCap := by simp [u3, Env.set_ne _ _ (by decide : vCap ≠ vK)]
      refine ⟨stF, 1 + (1 + (kp + 1)) + kr, Exec.whileTrue hguard (by decide) hbody hrec,
        by simpa [List.append_assoc] using hinvF,
        by omega, hinF, houtF.trans (hout_u2.trans rfl), ?_, ?_⟩
      · intro i h1 h2 h3 h4 h5 h6 h7 h8
        rw [hkeepF i h1 h2 h3 h4 h5 h6 h7 h8]
        simp only [u3, Env.set_ne _ _ h8]
        rw [hkeep_u2 i h1 h2 h3 h5 h6 h7]
        simp [u1, Env.set_ne _ _ h4]
      · simp only [List.length_cons]
        omega
  have hinv4 : BufInv W (done ++ [row.length] ++ []) s4 := by
    simpa using hinv3.set_other vK 0 (by decide) (by decide) (by decide) (by decide) s3.inStream
  obtain ⟨stF, kloop, hrun_loop, hinvF, hcapF, hinF, houtF, hkeepF, hkloop⟩ :=
    hloop [] row s4 hinv4
      (by simp [s4, Env.set_ne _ _ (by decide : vC ≠ vK), hs3_C])
      (by simp [s4])
      (by simp)
      (by simpa [s4, s2, s1] using hin3)
      (fun v hv => hvals v (List.mem_cons_of_mem _ hv))
  have hs2_cap : s2.env vCap = st.env vCap := by
    simp [s2, s1, Env.set_ne _ _ (by decide : vCap ≠ vVal), Env.set_ne _ _ (by decide : vCap ≠ vC)]
  have hs4_cap : s4.env vCap = s3.env vCap := by
    simp [s4, Env.set_ne _ _ (by decide : vCap ≠ vK)]
  refine ⟨stF, 1 + (1 + (k3 + (1 + kloop))),
    Exec.seq hreadC (Exec.seq hsetVal (Exec.seq hpush0 (Exec.seq hsetK hrun_loop))),
    by simpa [List.append_assoc] using hinvF,
    by omega, hinF, houtF.trans (hout3.trans rfl), ?_, ?_⟩
  · intro i h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [hkeepF i h1 h2 h3 h4 h5 h6 h7 h9]
    simp only [s4, Env.set_ne _ _ h9]
    rw [hkeep3 i h1 h2 h3 h5 h6 h7]
    simp [s2, s1, Env.set_ne _ _ h4, Env.set_ne _ _ h8]
  · simp only [List.length_cons]
    omega

private theorem readTable_sound {W : ℕ} {done : List ℕ} {tbl : List (List ℕ)} {rest : List ℕ}
    {st : State} (hinv : BufInv W done st)
    (hin : st.inStream = Code.encode (Value := ℕ) tbl ++ rest)
    (hw : 1 < W)
    (hvals : ∀ v ∈ Code.encode (Value := ℕ) tbl, v < W)
    (hroom : 4 * (done.length + (Code.encode (Value := ℕ) tbl).length) + 2 < W) :
    ∃ st' steps, Exec [] W readTableStmt st st' steps ∧
      BufInv W (done ++ Code.encode (Value := ℕ) tbl) st' ∧
      st.env vCap ≤ st'.env vCap ∧
      st'.inStream = rest ∧ st'.outStream = st.outStream ∧
      (∀ i, i ≠ vBlk → i ≠ vCap → i ≠ vLen → i ≠ vVal → i ≠ vNew → i ≠ vCopy →
        i ≠ vTmp → i ≠ vR → i ≠ vJ → i ≠ vC → i ≠ vK → st'.env i = st.env i) ∧
      steps ≤ 15 * (Code.encode (Value := ℕ) tbl).length + 13 * (st'.env vCap - st.env vCap) := by
  have henc : Code.encode (Value := ℕ) tbl = tbl.length :: tbl.flatMap (Code.encode (Value := ℕ)) := rfl
  rw [henc] at hin hvals hroom ⊢
  have hlenW : tbl.length < W := hvals tbl.length (by simp)
  let s1 : State :=
    { st with env := st.env.set vR tbl.length, inStream := tbl.flatMap (Code.encode (Value := ℕ)) ++ rest }
  have hreadR : Exec [] W (.readIn vR) st s1 1 := Exec.readIn st hin hlenW
  let s2 : State := { s1 with env := s1.env.set vVal tbl.length }
  have hsetVal : Exec [] W (.setVar vVal (.var vR)) s1 s2 1 := by
    apply Exec.setVar; simp [s1, evalExpr, hlenW]
  have hinv2 : BufInv W done s2 :=
    (hinv.set_other vR tbl.length (by decide) (by decide) (by decide) (by decide) _).set_other
      vVal tbl.length (by decide) (by decide) (by decide) (by decide) _
  obtain ⟨s3, k3, hpush0, hinv3, hcap3, hin3, hout3, hkeep3, hk3⟩ :=
    push_sound hinv2 hw (by simp [s2]) hlenW (by simp at hroom; omega)
  have hs3_R : s3.env vR = tbl.length := by
    rw [hkeep3 vR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [s2, s1, Env.set_ne _ _ (by decide : vR ≠ vVal)]
  let s4 : State := { s3 with env := s3.env.set vJ 0 }
  have hsetJ : Exec [] W (.setVar vJ (.lit 0)) s3 s4 1 := by
    apply Exec.setVar; simp [evalExpr, show 0 < W by omega]
  have hloop : ∀ (pref todo : List (List ℕ)) (stL : State)
      (hinvL : BufInv W (done ++ [tbl.length] ++ pref.flatMap (Code.encode (Value := ℕ))) stL)
      (hR : stL.env vR = tbl.length)
      (hJ : stL.env vJ = pref.length)
      (hsum : pref.length + todo.length = tbl.length)
      (hlen_flat : (pref.flatMap (Code.encode (Value := ℕ))).length +
        (todo.flatMap (Code.encode (Value := ℕ))).length =
        (tbl.flatMap (Code.encode (Value := ℕ))).length)
      (hinL : stL.inStream = todo.flatMap (Code.encode (Value := ℕ)) ++ rest)
      (htodoW : ∀ v ∈ todo.flatMap (Code.encode (Value := ℕ)), v < W),
      ∃ stF steps, Exec [] W
        (.whileLoop (.bin .less (.var vJ) (.var vR))
          (.seq readRowStmt (.setVar vJ (.bin .add (.var vJ) (.lit 1)))))
        stL stF steps ∧
        BufInv W (done ++ [tbl.length] ++ (pref ++ todo).flatMap (Code.encode (Value := ℕ))) stF ∧
        stL.env vCap ≤ stF.env vCap ∧
        stF.inStream = rest ∧ stF.outStream = stL.outStream ∧
        (∀ i, i ≠ vBlk → i ≠ vCap → i ≠ vLen → i ≠ vVal → i ≠ vNew → i ≠ vCopy →
          i ≠ vTmp → i ≠ vJ → i ≠ vC → i ≠ vK → stF.env i = stL.env i) ∧
        steps ≤ 12 * (todo.flatMap (Code.encode (Value := ℕ))).length +
          13 * (stF.env vCap - stL.env vCap) + 1 := by
    intro pref todo
    induction todo generalizing pref with
    | nil =>
      intro stL hinvL hR hJ hsum _ hinL _
      refine ⟨stL, 1, ?_, by simpa using hinvL, le_rfl, by simpa using hinL, rfl,
        fun _ _ _ _ _ _ _ _ _ _ _ => rfl, by omega⟩
      apply Exec.whileFalse
      have hjl : pref.length = tbl.length := by simp at hsum; omega
      simp [evalExpr, evalBinOp, hR, hJ, hjl, hlenW, hw]
    | cons r rs ih =>
      intro stL hinvL hR hJ hsum hlen_flat hinL htodoW
      have hjlt : pref.length < tbl.length := by simp at hsum; omega
      have hjW : pref.length < W := lt_trans hjlt hlenW
      have hj1W : pref.length + 1 < W := by omega
      have hguard : evalExpr W stL.env (.bin .less (.var vJ) (.var vR)) = some 1 := by
        simp [evalExpr, evalBinOp, hR, hJ, hjW, hlenW, hw, hjlt]
      have hin_r : stL.inStream = Code.encode (Value := ℕ) r ++ (rs.flatMap (Code.encode (Value := ℕ)) ++ rest) := by
        simpa [List.flatMap_cons, List.append_assoc] using hinL
      have hvals_r : ∀ v ∈ Code.encode (Value := ℕ) r, v < W :=
        fun v hv => htodoW v (by simp [List.flatMap_cons, hv])
      have hroom_r : 4 * ((done ++ [tbl.length] ++ pref.flatMap (Code.encode (Value := ℕ))).length +
          (Code.encode (Value := ℕ) r).length) + 2 < W := by
        rw [List.flatMap_cons, List.length_append] at hlen_flat
        simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at hroom ⊢
        omega
      obtain ⟨u1, kr, hrow, hinv_u1, hcap_u1, hin_u1, hout_u1, hkeep_u1, hkr⟩ :=
        readRow_sound hinvL hin_r hw hvals_r hroom_r
      have hu1_J : u1.env vJ = pref.length := by
        rw [hkeep_u1 vJ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
        exact hJ
      have hu1_R : u1.env vR = tbl.length := by
        rw [hkeep_u1 vR (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
        exact hR
      let u2 : State := { u1 with env := u1.env.set vJ (pref.length + 1) }
      have hinc : Exec [] W (.setVar vJ (.bin .add (.var vJ) (.lit 1))) u1 u2 1 := by
        apply Exec.setVar
        simp [evalExpr, evalBinOp, hu1_J, hjW, hw, hj1W]
      have hinv_u2 : BufInv W (done ++ [tbl.length] ++ (pref ++ [r]).flatMap (Code.encode (Value := ℕ))) u2 := by
        have hlist : done ++ [tbl.length] ++ pref.flatMap (Code.encode (Value := ℕ)) ++
            Code.encode (Value := ℕ) r =
            done ++ [tbl.length] ++ (pref ++ [r]).flatMap (Code.encode (Value := ℕ)) := by
          simp [List.flatMap_append, List.append_assoc]
        rw [← hlist]
        exact hinv_u1.set_other vJ (pref.length + 1) (by decide) (by decide) (by decide) (by decide) u1.inStream
      obtain ⟨stF, krest, hrec, hinvF, hcapF, hinF, houtF, hkeepF, hkrest⟩ :=
        ih (pref ++ [r]) u2 hinv_u2
          (by simp [u2, Env.set_ne _ _ (by decide : vR ≠ vJ), hu1_R])
          (by simp [u2])
          (by simp at hsum ⊢; omega)
          (by simp [List.flatMap_append, List.flatMap_cons] at hlen_flat ⊢; omega)
          hin_u1
          (fun v hv => htodoW v (by simp [List.flatMap_cons, hv]))
      have hcap_u2 : u2.env vCap = u1.env vCap := by simp [u2, Env.set_ne _ _ (by decide : vCap ≠ vJ)]
      have hr_len_pos : 1 ≤ (Code.encode (Value := ℕ) r).length := by
        rw [encode_list_nat]; simp
      refine ⟨stF, 1 + (kr + 1) + krest, Exec.whileTrue hguard (by decide) (Exec.seq hrow hinc) hrec,
        by simpa [List.append_assoc] using hinvF,
        by omega, hinF, houtF.trans hout_u1, ?_, ?_⟩
      · intro i h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
        rw [hkeepF i h1 h2 h3 h4 h5 h6 h7 h8 h9 h10]
        simp only [u2, Env.set_ne _ _ h8]
        exact hkeep_u1 i h1 h2 h3 h4 h5 h6 h7 h9 h10
      · simp only [List.flatMap_cons, List.length_append]
        omega
  have hinv4 : BufInv W (done ++ [tbl.length] ++ ([] : List (List ℕ)).flatMap (Code.encode (Value := ℕ))) s4 := by
    simpa using hinv3.set_other vJ 0 (by decide) (by decide) (by decide) (by decide) s3.inStream
  obtain ⟨stF, kloop, hrun_loop, hinvF, hcapF, hinF, houtF, hkeepF, hkloop⟩ :=
    hloop [] tbl s4 hinv4
      (by simp [s4, Env.set_ne _ _ (by decide : vR ≠ vJ), hs3_R])
      (by simp [s4])
      (by simp)
      (by simp)
      (by simpa [s4, s2, s1] using hin3)
      (fun v hv => hvals v (List.mem_cons_of_mem _ hv))
  have hs2_cap : s2.env vCap = st.env vCap := by
    simp [s2, s1, Env.set_ne _ _ (by decide : vCap ≠ vVal), Env.set_ne _ _ (by decide : vCap ≠ vR)]
  have hs4_cap : s4.env vCap = s3.env vCap := by
    simp [s4, Env.set_ne _ _ (by decide : vCap ≠ vJ)]
  refine ⟨stF, 1 + (1 + (k3 + (1 + kloop))),
    Exec.seq hreadR (Exec.seq hsetVal (Exec.seq hpush0 (Exec.seq hsetJ hrun_loop))),
    by simpa [List.append_assoc] using hinvF,
    by omega, hinF, houtF.trans (hout3.trans rfl), ?_, ?_⟩
  · intro i h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    rw [hkeepF i h1 h2 h3 h4 h5 h6 h7 h9 h10 h11]
    simp only [s4, Env.set_ne _ _ h9]
    rw [hkeep3 i h1 h2 h3 h5 h6 h7]
    simp [s2, s1, Env.set_ne _ _ h4, Env.set_ne _ _ h8]
  · simp only [List.length_cons]
    omega

private theorem readTables_sound {W : ℕ} (tables : List (List (List ℕ))) (rest : List ℕ)
    (hw : 1 < W)
    (hvals : ∀ v ∈ Code.encode (Value := ℕ) tables, v < W)
    (hroom : 4 * (Code.encode (Value := ℕ) tables).length + 2 < W) :
    ∃ st' steps, Exec [] W readTablesStmt
      ⟨Env.empty, [], Code.encode (Value := ℕ) tables ++ rest, []⟩ st' steps ∧
      BufInv W (Code.encode (Value := ℕ) tables) st' ∧
      st'.inStream = rest ∧ st'.outStream = [] ∧
      steps ≤ 50 * (Code.encode (Value := ℕ) tables).length + 20 := by
  have henc : Code.encode (Value := ℕ) tables =
      tables.length :: tables.flatMap (Code.encode (Value := ℕ)) := rfl
  rw [henc] at hvals hroom ⊢
  have hlenW : tables.length < W := hvals tables.length (by simp)
  let s0 : State := ⟨Env.empty, [], (tables.length :: tables.flatMap (Code.encode (Value := ℕ))) ++ rest, []⟩
  let s1 : State := { s0 with env := s0.env.set vBlk 0, heap := [Array.replicate 1 0] }
  have halloc0 : Exec [] W (.alloc vBlk (.lit 1) (.lit 0)) s0 s1 2 := by
    have h := Exec.alloc (procs := []) (W := W) (dst := vBlk) (lenE := .lit 1) (initE := .lit 0)
      (len := 1) (init := 0) s0 (by simp [evalExpr, hw]) (by simp [evalExpr, show 0 < W by omega])
      (by simp [s0]; omega)
    simpa [s1, s0] using h
  let s2 : State := { s1 with env := s1.env.set vCap 1 }
  have hsetCap : Exec [] W (.setVar vCap (.lit 1)) s1 s2 1 := by
    apply Exec.setVar; simp [evalExpr, hw]
  let s3 : State := { s2 with env := s2.env.set vLen 0 }
  have hsetLen : Exec [] W (.setVar vLen (.lit 0)) s2 s3 1 := by
    apply Exec.setVar; simp [evalExpr, show 0 < W by omega]
  let s4 : State :=
    { s3 with
      env := s3.env.set vS tables.length
      inStream := tables.flatMap (Code.encode (Value := ℕ)) ++ rest }
  have hreadS : Exec [] W (.readIn vS) s3 s4 1 := Exec.readIn s3 rfl hlenW
  let s5 : State := { s4 with env := s4.env.set vVal tables.length }
  have hsetVal : Exec [] W (.setVar vVal (.var vS)) s4 s5 1 := by
    apply Exec.setVar; simp [s4, evalExpr, hlenW]
  have hinv5 : BufInv W [] s5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp, ?_⟩
    · simp [s5, s4, s3, s2, s1, Env.set_ne _ _ (by decide : vBlk ≠ vVal),
        Env.set_ne _ _ (by decide : vBlk ≠ vS), Env.set_ne _ _ (by decide : vBlk ≠ vLen),
        Env.set_ne _ _ (by decide : vBlk ≠ vCap)]
    · simp [s5, s4, s3, s2, Env.set_ne _ _ (by decide : vCap ≠ vVal),
        Env.set_ne _ _ (by decide : vCap ≠ vS), Env.set_ne _ _ (by decide : vCap ≠ vLen)]
    · simp [s5, s4, s3, Env.set_ne _ _ (by decide : vLen ≠ vVal),
        Env.set_ne _ _ (by decide : vLen ≠ vS)]
    · simp [s5, s4, s3, s2, Env.set_ne _ _ (by decide : vCap ≠ vVal),
        Env.set_ne _ _ (by decide : vCap ≠ vS), Env.set_ne _ _ (by decide : vCap ≠ vLen)]
    · simp [s5, s4, s3, s2, Env.set_ne _ _ (by decide : vCap ≠ vVal),
        Env.set_ne _ _ (by decide : vCap ≠ vS), Env.set_ne _ _ (by decide : vCap ≠ vLen)]
    · simp [s5, s4, s3, s2, s1, Env.set_ne _ _ (by decide : vCap ≠ vVal),
        Env.set_ne _ _ (by decide : vCap ≠ vS), Env.set_ne _ _ (by decide : vCap ≠ vLen)]
    · simp [s5, s4, s3, s2, s1, Env.set_ne _ _ (by decide : vBlk ≠ vVal),
        Env.set_ne _ _ (by decide : vBlk ≠ vS), Env.set_ne _ _ (by decide : vBlk ≠ vLen),
        Env.set_ne _ _ (by decide : vBlk ≠ vCap), Env.set_ne _ _ (by decide : vCap ≠ vVal),
        Env.set_ne _ _ (by decide : vCap ≠ vS), Env.set_ne _ _ (by decide : vCap ≠ vLen)]
    · intro i hi
      have h1 : i ≠ vVal := fun h => hi (h ▸ by decide)
      have h2 : i ≠ vS := fun h => hi (h ▸ by decide)
      have h3 : i ≠ vLen := fun h => hi (h ▸ by decide)
      have h4 : i ≠ vCap := fun h => hi (h ▸ by decide)
      have h5 : i ≠ vBlk := fun h => hi (h ▸ by decide)
      simp [s5, s4, s3, s2, s1, s0, Env.empty, Env.set_ne _ _ h1,
        Env.set_ne _ _ h2, Env.set_ne _ _ h3, Env.set_ne _ _ h4, Env.set_ne _ _ h5]
  obtain ⟨s6, k6, hpush0, hinv6, hcap6, hin6, hout6, hkeep6, hk6⟩ :=
    push_sound hinv5 hw (by simp [s5]) hlenW (by simp only [List.length_nil, List.length_cons] at hroom ⊢; omega)
  have hs6_S : s6.env vS = tables.length := by
    rw [hkeep6 vS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [s5, s4, Env.set_ne _ _ (by decide : vS ≠ vVal)]
  let s7 : State := { s6 with env := s6.env.set vI 0 }
  have hsetI : Exec [] W (.setVar vI (.lit 0)) s6 s7 1 := by
    apply Exec.setVar; simp [evalExpr, show 0 < W by omega]
  have hloop : ∀ (pref todo : List (List (List ℕ))) (stL : State)
      (hinvL : BufInv W ([tables.length] ++ pref.flatMap (Code.encode (Value := ℕ))) stL)
      (hS : stL.env vS = tables.length)
      (hI : stL.env vI = pref.length)
      (hsum : pref.length + todo.length = tables.length)
      (hlen_flat : (pref.flatMap (Code.encode (Value := ℕ))).length +
        (todo.flatMap (Code.encode (Value := ℕ))).length =
        (tables.flatMap (Code.encode (Value := ℕ))).length)
      (hinL : stL.inStream = todo.flatMap (Code.encode (Value := ℕ)) ++ rest)
      (htodoW : ∀ v ∈ todo.flatMap (Code.encode (Value := ℕ)), v < W),
      ∃ stF steps, Exec [] W
        (.whileLoop (.bin .less (.var vI) (.var vS))
          (.seq readTableStmt (.setVar vI (.bin .add (.var vI) (.lit 1)))))
        stL stF steps ∧
        BufInv W ([tables.length] ++ (pref ++ todo).flatMap (Code.encode (Value := ℕ))) stF ∧
        stL.env vCap ≤ stF.env vCap ∧
        stF.inStream = rest ∧ stF.outStream = stL.outStream ∧
        steps ≤ 17 * (todo.flatMap (Code.encode (Value := ℕ))).length +
          13 * (stF.env vCap - stL.env vCap) + 1 := by
    intro pref todo
    induction todo generalizing pref with
    | nil =>
      intro stL hinvL hS hI hsum _ hinL _
      refine ⟨stL, 1, ?_, by simpa using hinvL, le_rfl, by simpa using hinL, rfl, by omega⟩
      apply Exec.whileFalse
      have hil : pref.length = tables.length := by simp at hsum; omega
      simp [evalExpr, evalBinOp, hS, hI, hil, hlenW, hw]
    | cons t ts ih =>
      intro stL hinvL hS hI hsum hlen_flat hinL htodoW
      have hilt : pref.length < tables.length := by simp at hsum; omega
      have hiW : pref.length < W := lt_trans hilt hlenW
      have hi1W : pref.length + 1 < W := by omega
      have hguard : evalExpr W stL.env (.bin .less (.var vI) (.var vS)) = some 1 := by
        simp [evalExpr, evalBinOp, hS, hI, hiW, hlenW, hw, hilt]
      have hin_t : stL.inStream = Code.encode (Value := ℕ) t ++ (ts.flatMap (Code.encode (Value := ℕ)) ++ rest) := by
        simpa [List.flatMap_cons, List.append_assoc] using hinL
      have hvals_t : ∀ v ∈ Code.encode (Value := ℕ) t, v < W :=
        fun v hv => htodoW v (by simp [List.flatMap_cons, hv])
      have hroom_t : 4 * (([tables.length] ++ pref.flatMap (Code.encode (Value := ℕ))).length +
          (Code.encode (Value := ℕ) t).length) + 2 < W := by
        rw [List.flatMap_cons, List.length_append] at hlen_flat
        simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at hroom ⊢
        omega
      obtain ⟨u1, kt, htbl, hinv_u1, hcap_u1, hin_u1, hout_u1, hkeep_u1, hkt⟩ :=
        readTable_sound hinvL hin_t hw hvals_t hroom_t
      have hu1_I : u1.env vI = pref.length := by
        rw [hkeep_u1 vI (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hI
      have hu1_S : u1.env vS = tables.length := by
        rw [hkeep_u1 vS (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hS
      let u2 : State := { u1 with env := u1.env.set vI (pref.length + 1) }
      have hinc : Exec [] W (.setVar vI (.bin .add (.var vI) (.lit 1))) u1 u2 1 := by
        apply Exec.setVar
        simp [evalExpr, evalBinOp, hu1_I, hiW, hw, hi1W]
      have hinv_u2 : BufInv W ([tables.length] ++ (pref ++ [t]).flatMap (Code.encode (Value := ℕ))) u2 := by
        have hlist : [tables.length] ++ pref.flatMap (Code.encode (Value := ℕ)) ++
            Code.encode (Value := ℕ) t =
            [tables.length] ++ (pref ++ [t]).flatMap (Code.encode (Value := ℕ)) := by
          simp [List.flatMap_append, List.append_assoc]
        rw [← hlist]
        exact hinv_u1.set_other vI (pref.length + 1) (by decide) (by decide) (by decide) (by decide) u1.inStream
      obtain ⟨stF, krest, hrec, hinvF, hcapF, hinF, houtF, hkrest⟩ :=
        ih (pref ++ [t]) u2 hinv_u2
          (by simp [u2, Env.set_ne _ _ (by decide : vS ≠ vI), hu1_S])
          (by simp [u2])
          (by simp at hsum ⊢; omega)
          (by simp [List.flatMap_append, List.flatMap_cons] at hlen_flat ⊢; omega)
          hin_u1
          (fun v hv => htodoW v (by simp [List.flatMap_cons, hv]))
      have hcap_u2 : u2.env vCap = u1.env vCap := by simp [u2, Env.set_ne _ _ (by decide : vCap ≠ vI)]
      have ht_len_pos : 1 ≤ (Code.encode (Value := ℕ) t).length := by
        change 1 ≤ (t.length :: t.flatMap (Code.encode (Value := ℕ))).length
        simp
      refine ⟨stF, 1 + (kt + 1) + krest, Exec.whileTrue hguard (by decide) (Exec.seq htbl hinc) hrec,
        by simpa [List.append_assoc] using hinvF,
        by omega, hinF, houtF.trans hout_u1, ?_⟩
      simp only [List.flatMap_cons, List.length_append]
      omega
  have hinv7 : BufInv W ([tables.length] ++ ([] : List (List (List ℕ))).flatMap (Code.encode (Value := ℕ))) s7 := by
    simpa using hinv6.set_other vI 0 (by decide) (by decide) (by decide) (by decide) s6.inStream
  obtain ⟨stF, kloop, hrun_loop, hinvF, hcapF, hinF, houtF, hkloop⟩ :=
    hloop [] tables s7 hinv7
      (by simp [s7, Env.set_ne _ _ (by decide : vS ≠ vI), hs6_S])
      (by simp [s7])
      (by simp)
      (by simp)
      (by simpa [s7, s5, s4] using hin6)
      (fun v hv => hvals v (List.mem_cons_of_mem _ hv))
  have hs5_cap : s5.env vCap = 1 := by
    simp [s5, s4, s3, s2, Env.set_ne _ _ (by decide : vCap ≠ vVal),
      Env.set_ne _ _ (by decide : vCap ≠ vS), Env.set_ne _ _ (by decide : vCap ≠ vLen)]
  have hs7_cap : s7.env vCap = s6.env vCap := by simp [s7, Env.set_ne _ _ (by decide : vCap ≠ vI)]
  have hcapF_le : stF.env vCap ≤ 2 * (tables.length :: tables.flatMap (Code.encode (Value := ℕ))).length + 1 :=
    by simpa using hinvF.cap_le_two
  refine ⟨stF, 2 + (1 + (1 + (1 + (1 + (k6 + (1 + kloop)))))),
    Exec.seq halloc0 (Exec.seq hsetCap (Exec.seq hsetLen (Exec.seq hreadS (Exec.seq hsetVal
      (Exec.seq hpush0 (Exec.seq hsetI hrun_loop)))))),
    by simpa using hinvF, hinF, houtF.trans (hout6.trans rfl), ?_⟩
  simp only [List.length_cons] at hcapF_le ⊢
  omega

private theorem readBits_sound {W : ℕ} (bits rest : List ℕ) (st : State)
    (hw : 1 < W) (hheapW : st.heap.length < W)
    (hin : st.inStream = Code.encode (Value := ℕ) bits ++ rest)
    (hvals : ∀ v ∈ Code.encode (Value := ℕ) bits, v < W) :
    ∃ env', Exec [] W readBitsStmt st
      { st with
        env := env'
        heap := st.heap ++ [bits.toArray]
        inStream := rest }
      (5 * bits.length + 4) ∧
      env' vBitsLen = bits.length ∧
      env' vBitsBlk = st.heap.length ∧
      (∀ i, i ≠ vBitsLen → i ≠ vBitsBlk → i ≠ vBitsIdx → i ≠ vBitsVal → env' i = st.env i) := by
  rw [encode_list_nat] at hin hvals
  have hlenW : bits.length < W := hvals bits.length (by simp)
  let s1 : State := { st with env := st.env.set vBitsLen bits.length, inStream := bits ++ rest }
  have hreadL : Exec [] W (.readIn vBitsLen) st s1 1 := Exec.readIn st hin hlenW
  let s2 : State :=
    { s1 with env := s1.env.set vBitsBlk st.heap.length, heap := st.heap ++ [Array.replicate bits.length 0] }
  have halloc : Exec [] W (.alloc vBitsBlk (.var vBitsLen) (.lit 0)) s1 s2 (bits.length + 1) := by
    apply Exec.alloc
    · simp [s1, evalExpr, hlenW]
    · simp [evalExpr, show 0 < W by omega]
    · exact hheapW
  let s3 : State := { s2 with env := s2.env.set vBitsIdx 0 }
  have hinit : Exec [] W (.setVar vBitsIdx (.lit 0)) s2 s3 1 := by
    apply Exec.setVar; simp [evalExpr, show 0 < W by omega]
  have hloop : ∀ (done todo : List ℕ) (env : Env)
      (hL : env vBitsLen = done.length + todo.length)
      (hB : env vBitsBlk = st.heap.length)
      (hI : env vBitsIdx = done.length)
      (hsum : done.length + todo.length = bits.length)
      (htodoW : ∀ v ∈ todo, v < W),
      ∃ env', Exec [] W
        (.whileLoop (.bin .less (.var vBitsIdx) (.var vBitsLen))
          (.seq (.readIn vBitsVal)
            (.seq (.store (.var vBitsBlk) (.var vBitsIdx) (.var vBitsVal))
              (.setVar vBitsIdx (.bin .add (.var vBitsIdx) (.lit 1))))))
        ⟨env, st.heap ++ [(done ++ List.replicate todo.length 0).toArray], todo ++ rest, st.outStream⟩
        ⟨env', st.heap ++ [(done ++ todo).toArray], rest, st.outStream⟩
        (4 * todo.length + 1) ∧
        (∀ i, i ≠ vBitsIdx → i ≠ vBitsVal → env' i = env i) := by
    intro done todo
    induction todo generalizing done with
    | nil =>
      intro env hL hB hI hsum _
      refine ⟨env, ?_, fun _ _ _ => rfl⟩
      simp only [List.length_nil, List.replicate_zero, List.append_nil, List.nil_append,
        Nat.mul_zero, Nat.zero_add, Nat.add_zero] at *
      apply Exec.whileFalse
      simp [evalExpr, evalBinOp, hL, hI, hsum, hlenW, hw]
    | cons x xs ih =>
      intro env hL hB hI hsum htodoW
      have hxW : x < W := htodoW x (by simp)
      have hlt : done.length < done.length + (x :: xs).length := by simp
      have hlen_eq : done.length + (x :: xs).length = bits.length := hsum
      have hdW : done.length < W := by omega
      have hd1W : done.length + 1 < W := by omega
      set a := (done ++ List.replicate (x :: xs).length 0).toArray
      have hi : done.length < a.size := by simp [a]
      let u0 : State := ⟨env, st.heap ++ [a], (x :: xs) ++ rest, st.outStream⟩
      let env1 := env.set vBitsVal x
      let u1 : State := ⟨env1, st.heap ++ [a], xs ++ rest, st.outStream⟩
      let u2 : State := ⟨env1, st.heap ++ [a.set done.length x hi], xs ++ rest, st.outStream⟩
      let env2 := env1.set vBitsIdx (done.length + 1)
      let u3 : State := ⟨env2, st.heap ++ [a.set done.length x hi], xs ++ rest, st.outStream⟩
      have hL' : env vBitsLen = bits.length := hL.trans hsum
      have hguard : evalExpr W u0.env (.bin .less (.var vBitsIdx) (.var vBitsLen)) = some 1 := by
        have hlt2 : done.length < bits.length := by omega
        simp [u0, evalExpr, evalBinOp, hI, hL', hdW, hlenW, hw, hlt2]
      have hread : Exec [] W (.readIn vBitsVal) u0 u1 1 := Exec.readIn u0 rfl hxW
      have hstore : Exec [] W (.store (.var vBitsBlk) (.var vBitsIdx) (.var vBitsVal)) u1 u2 1 := by
        have h := Exec.store (procs := []) (W := W) (b := st.heap.length) (idx := done.length)
          (v := x) (a := a) (blkE := .var vBitsBlk) (idxE := .var vBitsIdx) (valE := .var vBitsVal) u1
          (by simp [u1, env1, evalExpr, hB, hheapW])
          (by simp [u1, env1, evalExpr, hI, hdW])
          (by simp [u1, env1, evalExpr, hxW])
          (by simp [u1]) hi
        simpa [u1, u2, List.set_append_right] using h
      have hinc : Exec [] W (.setVar vBitsIdx (.bin .add (.var vBitsIdx) (.lit 1))) u2 u3 1 := by
        apply Exec.setVar
        simp [u2, env1, evalExpr, evalBinOp, Env.set_ne _ _ (by decide : vBitsIdx ≠ vBitsVal),
          hI, hdW, hw, hd1W]
      have ha_eq : a.set done.length x hi = ((done ++ [x]) ++ List.replicate xs.length 0).toArray := by
        apply Array.ext'
        simp [a, List.replicate_succ, List.set_append_right, List.append_assoc]
      obtain ⟨env', hrec, hkeep⟩ := ih (done ++ [x]) env2
        (by simp [env2, env1, Env.set_ne _ _ (by decide : vBitsLen ≠ vBitsIdx),
          Env.set_ne _ _ (by decide : vBitsLen ≠ vBitsVal), hL]; omega)
        (by simp [env2, env1, Env.set_ne _ _ (by decide : vBitsBlk ≠ vBitsIdx),
          Env.set_ne _ _ (by decide : vBitsBlk ≠ vBitsVal), hB])
        (by simp [env2])
        (by simp at hsum ⊢; omega)
        (fun v hv => htodoW v (List.mem_cons_of_mem _ hv))
      have hrec' : Exec [] W
          (.whileLoop (.bin .less (.var vBitsIdx) (.var vBitsLen))
            (.seq (.readIn vBitsVal)
              (.seq (.store (.var vBitsBlk) (.var vBitsIdx) (.var vBitsVal))
                (.setVar vBitsIdx (.bin .add (.var vBitsIdx) (.lit 1))))))
          u3 ⟨env', st.heap ++ [(done ++ (x :: xs)).toArray], rest, st.outStream⟩
          (4 * xs.length + 1) := by
        simpa [u3, ha_eq, List.append_assoc] using hrec
      have hrun := Exec.whileTrue hguard (by decide) (Exec.seq hread (Exec.seq hstore hinc)) hrec'
      refine ⟨env', ?_, fun i h1 h2 => ?_⟩
      · have hst : 1 + (1 + (1 + 1)) + (4 * xs.length + 1) = 4 * (x :: xs).length + 1 := by
          simp; omega
        rw [← hst]
        exact hrun
      · rw [hkeep i h1 h2]
        simp [env2, env1, Env.set_ne _ _ h1, Env.set_ne _ _ h2]
  obtain ⟨env', hrec, hkeep⟩ := hloop [] bits s3.env
    (by simp [s3, s2, s1, Env.set_ne _ _ (by decide : vBitsLen ≠ vBitsIdx),
      Env.set_ne _ _ (by decide : vBitsLen ≠ vBitsBlk)])
    (by simp [s3, s2, Env.set_ne _ _ (by decide : vBitsBlk ≠ vBitsIdx)])
    (by simp [s3])
    (by simp)
    (fun v hv => hvals v (List.mem_cons_of_mem _ hv))
  have hrec' : Exec [] W
      (.whileLoop (.bin .less (.var vBitsIdx) (.var vBitsLen))
        (.seq (.readIn vBitsVal)
          (.seq (.store (.var vBitsBlk) (.var vBitsIdx) (.var vBitsVal))
            (.setVar vBitsIdx (.bin .add (.var vBitsIdx) (.lit 1))))))
      s3 { st with env := env', heap := st.heap ++ [bits.toArray], inStream := rest }
      (4 * bits.length + 1) := by
    simpa [s3, s2, s1] using hrec
  have htot := Exec.seq hreadL (Exec.seq halloc (Exec.seq hinit hrec'))
  refine ⟨env', ?_, ?_, ?_, ?_⟩
  · have hst : 1 + (bits.length + 1 + (1 + (4 * bits.length + 1))) = 5 * bits.length + 4 := by omega
    rw [← hst]
    exact htot
  · rw [hkeep vBitsLen (by decide) (by decide)]
    simp [s3, s2, s1, Env.set_ne _ _ (by decide : vBitsLen ≠ vBitsIdx),
      Env.set_ne _ _ (by decide : vBitsLen ≠ vBitsBlk)]
  · rw [hkeep vBitsBlk (by decide) (by decide)]
    simp [s3, s2, Env.set_ne _ _ (by decide : vBitsBlk ≠ vBitsIdx)]
  · intro i h1 h2 h3 h4
    rw [hkeep i h3 h4]
    simp [s3, s2, s1, Env.set_ne _ _ h3, Env.set_ne _ _ h2, Env.set_ne _ _ h1]

/-- Complete execution theorem for `loadRawTrialStmt`: from the raw encoded stream of
`(tables, bits)`, produces a physical state `tMid` satisfying `Handles.View 2 s tMid`
where `s` is `Resident limit W (Code.encode tables, bits)`. -/
theorem loadRawTrial_sound {W limit : ℕ} (tables : List (List (List ℕ))) (bits : List ℕ)
    (hlim : limit + 1 < W)
    (hvals1 : ∀ v ∈ Code.encode (Value := ℕ) tables, v < W)
    (hvals2 : ∀ v ∈ Code.encode (Value := ℕ) bits, v < W)
    (hroom : 4 * (Code.encode (Value := ℕ) tables).length + bits.length + 10 < W) :
    let raw := Code.encode (Value := ℕ) tables
    ∃ (tMid : State) (steps : ℕ),
      Exec [] W loadRawTrialStmt
        ⟨Env.empty, [], raw ++ Code.encode (Value := ℕ) bits, []⟩ tMid steps ∧
      steps ≤ 60 * (raw.length + bits.length + 1) ∧
      tMid.heap.length ≤ 2 * raw.length + 4 ∧
      ∃ (s : State),
        Resident limit W (raw, bits) s ∧
        View 2 s tMid := by
  intro raw
  have hw : 1 < W := by omega
  obtain ⟨s1, k1, h1, hinv1, hin1, hout1, hk1⟩ :=
    readTables_sound tables (Code.encode (Value := ℕ) bits) hw hvals1 (by omega)
  set g := s1.heap.length
  have hraw_def : raw = Code.encode (Value := ℕ) tables := rfl
  have hg_le : g ≤ 2 * raw.length + 1 := hinv1.heap_le_cap.trans hinv1.cap_le_two
  have hgW : g < W := by rw [hraw_def] at hg_le; omega
  have hrawW : raw.length < W := by rw [hraw_def]; omega
  have hblkW : s1.env vBlk < W := lt_of_lt_of_le hinv1.blk_lt hgW.le
  -- Allocate `vFinal0` of exact length `raw.length`
  let s2 : State :=
    { s1 with
      env := s1.env.set vFinal0 g
      heap := s1.heap ++ [Array.replicate raw.length 0] }
  have halloc0 : Exec [] W (.alloc vFinal0 (.var vLen) (.lit 0)) s1 s2 (raw.length + 1) := by
    apply Exec.alloc
    · simp [evalExpr, hinv1.len_eq, ← hraw_def, hrawW]
    · simp [evalExpr, show 0 < W by omega]
    · exact hgW
  have hA2 : s2.heap[s1.env vBlk]? =
      some (raw ++ List.replicate (s1.env vCap - raw.length) 0).toArray := by
    rw [List.getElem?_append_left hinv1.blk_lt]
    exact hinv1.arr_eq
  have hB2 : s2.heap[g]? = some (List.replicate raw.length 0 ++ []).toArray := by
    simp [s2, g]
  obtain ⟨env3, hcopy, hkeep3⟩ := copyLoop_sound (src := vBlk) (dst := vFinal0) (count := vLen)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    s2 (s1.env vBlk) g raw.length raw (List.replicate (s1.env vCap - raw.length) 0) [] hw
    (by simp [s2])
    (by simp [s2])
    (by simp [s2, hinv1.len_eq, ← hraw_def])
    hrawW hblkW hgW (Nat.ne_of_lt hinv1.blk_lt) rfl hinv1.vals_lt hA2 hB2
  have hheap3_eq : s2.heap.set g raw.toArray = s1.heap ++ [raw.toArray] := by
    simp [s2, g, List.set_append_right]
  let s3 : State := { s2 with env := env3, heap := s1.heap ++ [raw.toArray] }
  have hcopy' : Exec [] W (copyLoopStmt vBlk vFinal0 vLen) s2 s3 (4 * raw.length + 2) := by
    simpa [s3, hheap3_eq] using hcopy
  -- Read `bits` into `vBitsBlk = g + 1`
  have hs3_heap_len : s3.heap.length = g + 1 := by simp [s3, g]
  obtain ⟨env4, hbits, henv4_bl, henv4_bb, hkeep4⟩ :=
    readBits_sound bits [] s3 hw (by rw [hs3_heap_len]; rw [hraw_def] at hg_le; omega)
      (by simpa [s3, s2] using hin1) hvals2
  let s4 : State :=
    { s3 with env := env4, heap := s3.heap ++ [bits.toArray], inStream := [] }
  have hbits' : Exec [] W readBitsStmt s3 s4 (5 * bits.length + 4) := hbits
  have henv4_len : env4 vLen = raw.length := by
    rw [hkeep4 vLen (by decide) (by decide) (by decide) (by decide)]
    change env3 vLen = raw.length
    rw [hkeep3 vLen (by decide) (by decide)]
    simp [s2, hinv1.len_eq, ← hraw_def]
  have henv4_fin : env4 vFinal0 = g := by
    rw [hkeep4 vFinal0 (by decide) (by decide) (by decide) (by decide)]
    change env3 vFinal0 = g
    rw [hkeep3 vFinal0 (by decide) (by decide)]
    simp [s2]
  have henv4_bb' : env4 vBitsBlk = g + 1 := by rw [henv4_bb, hs3_heap_len]
  have henv4_zero : ∀ i, i % 4 ≠ 2 → env4 i = 0 := by
    intro i hi
    have hne1 : i ≠ vBitsLen := by intro h; subst h; exact hi (by decide)
    have hne2 : i ≠ vBitsBlk := by intro h; subst h; exact hi (by decide)
    have hne3 : i ≠ vBitsIdx := by intro h; subst h; exact hi (by decide)
    have hne4 : i ≠ vBitsVal := by intro h; subst h; exact hi (by decide)
    have hne5 : i ≠ vCopy := by intro h; subst h; exact hi (by decide)
    have hne6 : i ≠ vTmp := by intro h; subst h; exact hi (by decide)
    have hne7 : i ≠ vFinal0 := by intro h; subst h; exact hi (by decide)
    rw [hkeep4 i hne1 hne2 hne3 hne4]
    change env3 i = 0
    rw [hkeep3 i hne5 hne6]
    simp only [s2, Env.set_ne _ _ hne7]
    exact hinv1.no_clobber i hi
  have hbitsW : bits.length < W := by
    rw [encode_list_nat] at hvals2
    exact hvals2 bits.length (by simp)
  have hg1W : g + 1 < W := by rw [hraw_def] at hg_le; omega
  -- Set `reg 0`, `reg 1`, `ptr 0`, `ptr 1`, `gap`
  let e5 := env4.set (reg 0) raw.length
  let s5 : State := { s4 with env := e5 }
  have h5 : Exec [] W (.setVar (reg 0) (.var vLen)) s4 s5 1 := by
    apply Exec.setVar; simp [s4, evalExpr, henv4_len, hrawW]
  let e6 := e5.set (reg 1) bits.length
  let s6 : State := { s5 with env := e6 }
  have h6 : Exec [] W (.setVar (reg 1) (.var vBitsLen)) s5 s6 1 := by
    apply Exec.setVar
    simp [s5, e5, evalExpr, Env.set_ne _ _ (by decide : vBitsLen ≠ reg 0), henv4_bl, hbitsW]
  let e7 := e6.set (ptr 0) g
  let s7 : State := { s6 with env := e7 }
  have h7 : Exec [] W (.setVar (ptr 0) (.var vFinal0)) s6 s7 1 := by
    apply Exec.setVar
    simp [s6, e6, e5, evalExpr, Env.set_ne _ _ (by decide : vFinal0 ≠ reg 1),
      Env.set_ne _ _ (by decide : vFinal0 ≠ reg 0), henv4_fin, hgW]
  let e8 := e7.set (ptr 1) (g + 1)
  let s8 : State := { s7 with env := e8 }
  have h8 : Exec [] W (.setVar (ptr 1) (.var vBitsBlk)) s7 s8 1 := by
    apply Exec.setVar
    simp [s7, e7, e6, e5, evalExpr, Env.set_ne _ _ (by decide : vBitsBlk ≠ ptr 0),
      Env.set_ne _ _ (by decide : vBitsBlk ≠ reg 1), Env.set_ne _ _ (by decide : vBitsBlk ≠ reg 0),
      henv4_bb', hg1W]
  let e9 := e8.set gap g
  let s9 : State := { s8 with env := e9 }
  have h9 : Exec [] W (.setVar gap (.var vFinal0)) s8 s9 1 := by
    apply Exec.setVar
    simp [s8, e8, e7, e6, e5, evalExpr, Env.set_ne _ _ (by decide : vFinal0 ≠ ptr 1),
      Env.set_ne _ _ (by decide : vFinal0 ≠ ptr 0), Env.set_ne _ _ (by decide : vFinal0 ≠ reg 1),
      Env.set_ne _ _ (by decide : vFinal0 ≠ reg 0), henv4_fin, hgW]
  have hfull : Exec [] W loadRawTrialStmt _ s9
      (k1 + ((raw.length + 1) + ((4 * raw.length + 2) + ((5 * bits.length + 4) + (1 + (1 + (1 + (1 + 1)))))))) :=
    Exec.seq h1 (Exec.seq halloc0 (Exec.seq hcopy' (Exec.seq hbits'
      (Exec.seq h5 (Exec.seq h6 (Exec.seq h7 (Exec.seq h8 h9)))))))
  -- Construct logical resident state `sLog` for `(raw, bits) : List ℕ × List ℕ`
  let envLog : Env := (Env.empty.set 0 raw.length).set 1 bits.length
  let sLog : State := ⟨envLog, [raw.toArray, bits.toArray], [], []⟩
  have hRes : Resident limit W (raw, bits) sLog := by
    refine ⟨hlim, rfl, rfl, rfl, by simp [sLog]; omega, ?_, ?_, ?_⟩
    · intro a ha v hv
      simp only [sLog, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hvals1 v (by simpa using hv)
      · rw [encode_list_nat] at hvals2
        exact hvals2 v (List.mem_cons_of_mem _ (by simpa using hv))
    · intro v hv
      change v ∈ [raw.length, bits.length] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hrawW
      · exact hbitsW
    · intro i hi
      change i < 2 at hi
      interval_cases i
      · simp [sLog, envLog, Env.set, Layout.fields]
      · simp [sLog, envLog, Env.set, Layout.fields]
  have hView : View 2 sLog s9 := by
    have hs9_heap : s9.heap = s1.heap ++ [raw.toArray, bits.toArray] := by
      simp [s9, s8, s7, s6, s5, s4, s3, List.append_assoc]
    have hs9_gap : s9.env gap = g := by simp [s9, e9]
    have hs9_ptr0 : s9.env (ptr 0) = g := by
      simp [s9, e9, e8, e7, Env.set_ne _ _ (by decide : ptr 0 ≠ gap),
        Env.set_ne _ _ (by decide : ptr 0 ≠ ptr 1)]
    have hs9_ptr1 : s9.env (ptr 1) = g + 1 := by
      simp [s9, e9, e8, Env.set_ne _ _ (by decide : ptr 1 ≠ gap)]
    have haddr : ∀ b, address 2 s9.env b = b + g := by
      intro b
      unfold address
      by_cases hb : b < 2
      · rw [if_pos hb]
        interval_cases b
        · simpa using hs9_ptr0
        · simpa [Nat.add_comm] using hs9_ptr1
      · rw [if_neg hb, hs9_gap]
    refine ⟨?_, rfl, by simpa [s9, s8, s7, s6, s5, s4, s3, s2] using hout1, by simp [sLog], ?_, ?_, ?_⟩
    · intro i
      by_cases hi0 : i = 0
      · subst hi0
        simp [s9, e9, e8, e7, e6, e5, sLog, envLog,
          Env.set_ne _ _ (by decide : reg 0 ≠ gap), Env.set_ne _ _ (by decide : reg 0 ≠ ptr 1),
          Env.set_ne _ _ (by decide : reg 0 ≠ ptr 0), Env.set_ne _ _ (by decide : reg 0 ≠ reg 1)]
      · by_cases hi1 : i = 1
        · subst hi1
          simp [s9, e9, e8, e7, e6, sLog, envLog,
            Env.set_ne _ _ (by decide : reg 1 ≠ gap), Env.set_ne _ _ (by decide : reg 1 ≠ ptr 1),
            Env.set_ne _ _ (by decide : reg 1 ≠ ptr 0)]
        · have hne_g : reg i ≠ gap := by change 4 * i ≠ 3; omega
          have hne_p1 : reg i ≠ ptr 1 := by change 4 * i ≠ 5; omega
          have hne_p0 : reg i ≠ ptr 0 := by change 4 * i ≠ 1; omega
          have hne_r1 : reg i ≠ reg 1 := by change 4 * i ≠ 4; omega
          have hne_r0 : reg i ≠ reg 0 := by change 4 * i ≠ 0; omega
          simp only [s9, e9, e8, e7, e6, e5, Env.set_ne _ _ hne_g, Env.set_ne _ _ hne_p1,
            Env.set_ne _ _ hne_p0, Env.set_ne _ _ hne_r1, Env.set_ne _ _ hne_r0]
          rw [henv4_zero (reg i) (by change (4 * i) % 4 ≠ 2; omega)]
          simp [sLog, envLog, Env.empty, Env.set_ne _ _ hi1, Env.set_ne _ _ hi0]
    · rw [hs9_heap, hs9_gap]
      simp [sLog, g]; omega
    · intro b1 b2 heq
      rw [haddr b1, haddr b2] at heq
      omega
    · intro b
      rw [haddr b, hs9_heap]
      rw [List.getElem?_append_right (by omega : s1.heap.length ≤ b + g)]
      have hsub : b + g - s1.heap.length = b := by omega
      rw [hsub]
  refine ⟨s9, _, hfull, by rw [hraw_def] at *; omega, ?_, sLog, hRes, hView⟩
  simp only [s9, s8, s7, s6, s5, s4, s3, List.length_append, List.length_singleton]
  omega

/-! ## 4. Compiling any `VerifiedRegion (f : List ℕ × List ℕ → Output)` to `Trial α r` -/

private abbrev RawPair := List ℕ × List ℕ

private def rawEmitProg {f : RawPair → Output} (R : VerifiedRegion f) : Prog :=
  let w := (Field.root Output R.limit).output
  let body : Stmt :=
    .seq loadRawTrialStmt
      (.seq R.code.stmt
        (adapt (Layout.count (A := Output)) (Layout.count (A := Output)) w.stmt))
  { mainLocals := body.maxVar, main := body }

private theorem rawEmitProg_wf {f : RawPair → Output} (R : VerifiedRegion f) :
    (rawEmitProg R).wf :=
  ⟨le_rfl, ⟨loadRawTrialStmt_wf, ⟨R.code.formed, adapt_formed ..⟩⟩, by simp [rawEmitProg]⟩

/-- `Code.encode` of a `Trial α r` splits into `Code.encode (PublicInput.encode t.input)`
and `Code.encode ((List.ofFn t.bits).map Fin.val)`. -/
theorem trial_encode_eq {α : Type} [PublicInput α] {r : α → ℕ} (t : Trial α r) :
    Code.encode (Value := ℕ) t =
      Code.encode (Value := ℕ) (PublicInput.encode t.input) ++
      Code.encode (Value := ℕ) ((List.ofFn t.bits).map Fin.val) := rfl

/-- `WordCodeCompat` for `Trial α r`, derived from `WordCodeCompat.ofInj`. -/
theorem trial_wordCodeCompat {α : Type} [PublicInput α] {r : α → ℕ} :
    WordCodeCompat (Trial α r) := by
  letI : Nonempty (Trial α r) := ⟨⟨PublicInput.witness, fun _ => 0⟩⟩
  exact WordCodeCompat.ofInj Trial.data Trial.data_injective

/-- Compile ANY `VerifiedRegion (f : List ℕ × List ℕ → Output)` into a `TDAlgorithm` on
`Trial α r`, paying only `O(R.plan.cost (raw, xs) + raw.length + xs.length + 1)`. -/
theorem publishPublicRegion {α : Type} [PublicInput α] (r : α → ℕ)
    (f : List ℕ × List ℕ → Output) (R : VerifiedRegion f) :
    ∃ C : ℕ,
      (tdWordRAM operations).SolvableWithin
        ⟨fun (t : Trial α r) (y : Output) =>
          y = f (Code.encode (Value := ℕ) (PublicInput.encode t.input),
            (List.ofFn t.bits).map Fin.val)⟩
        (fun t =>
          let raw := Code.encode (Value := ℕ) (PublicInput.encode t.input)
          let xs := (List.ofFn t.bits).map Fin.val
          C * (R.plan.cost (raw, xs) + raw.length + xs.length + 1)) := by
  letI : WordCodeCompat (Trial α r) := trial_wordCodeCompat
  letI : Growth R.plan.cost := R.growth
  let prog := rawEmitProg R
  let wOut := (Field.root Output R.limit).output
  let outOvh := overhead (Layout.count (A := Output)) (Layout.count (A := Output))
  let toRaw (t : Trial α r) : RawPair :=
    (Code.encode (Value := ℕ) (PublicInput.encode t.input),
      (List.ofFn t.bits).map Fin.val)
  -- Check `inputMetric (toRaw t) ≤ 2 * inputMetric t + 2`
  have hmetric_le : ∀ t : Trial α r, inputMetric (toRaw t) ≤ 2 * inputMetric t + 2 := by
    intro t
    have henc : Code.encode (Value := ℕ) t = (toRaw t).1 ++ Code.encode (Value := ℕ) (toRaw t).2 := rfl
    have hlen_t : (Code.encode (Value := ℕ) t).length ≤ inputMetric t := length_le_inputMetric t
    have hlen1 : (toRaw t).1.length ≤ inputMetric t := by
      rw [henc, List.length_append] at hlen_t; omega
    have hlen2 : (Code.encode (Value := ℕ) (toRaw t).2).length ≤ inputMetric t := by
      rw [henc, List.length_append] at hlen_t; omega
    have hlen_raw : (Code.encode (Value := ℕ) (toRaw t)).length ≤ 2 * inputMetric t + 2 := by
      change (Code.encode (Value := ℕ) (toRaw t).1 ++ Code.encode (Value := ℕ) (toRaw t).2).length ≤ _
      rw [List.length_append, encode_list_nat, List.length_cons]
      omega
    apply WordMetric.metric_le _ hlen_raw
    apply WordMetric.prod
    · apply WordMetric.list (by change (toRaw t).1.length ≤ _; omega)
      intro v hv
      apply WordMetric.nat
      have hmem : v ∈ Code.encode (Value := ℕ) t := by rw [henc]; exact List.mem_append_left _ hv
      exact (le_inputMetric t hmem).trans (by omega)
    · intro v hv
      have hmem : v ∈ Code.encode (Value := ℕ) t := by rw [henc]; exact List.mem_append_right _ hv
      exact (le_inputMetric t hmem).trans (by omega)
  let baseCost (t : Trial α r) : ℕ :=
    R.plan.cost (toRaw t) + (toRaw t).1.length + (toRaw t).2.length + 1
  have hGrowth_cost : Growth baseCost := by
    have h1 : Growth (fun t : Trial α r => R.plan.cost (toRaw t)) := by
      obtain ⟨C, d, hCd⟩ := R.growth.bound
      refine ⟨C * 4 ^ d, d, fun t => ?_⟩
      have hm := hmetric_le t
      have hbase : inputMetric (toRaw t) + 2 ≤ 4 * (inputMetric t + 2) := by omega
      calc R.plan.cost (toRaw t)
          ≤ C * (inputMetric (toRaw t) + 2) ^ d := hCd (toRaw t)
        _ ≤ C * (4 * (inputMetric t + 2)) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase d)
        _ = C * 4 ^ d * (inputMetric t + 2) ^ d := by rw [Nat.mul_pow]; ring
    have h2 : Growth (fun t : Trial α r => (toRaw t).1.length) :=
      Growth.of_le (g := fun t : Trial α r => inputMetric t) (fun t => by
        dsimp only [toRaw]
        have h := length_le_inputMetric t
        rw [trial_encode_eq, List.length_append] at h
        omega)
    have h3 : Growth (fun t : Trial α r => (toRaw t).2.length) :=
      Growth.of_le (g := fun t : Trial α r => inputMetric t) (fun t => by
        dsimp only [toRaw]
        have h := length_le_inputMetric t
        rw [trial_encode_eq, List.length_append, encode_list_nat, List.length_cons] at h
        omega)
    unfold baseCost
    infer_instance
  let W0 (t : Trial α r) : ℕ := R.limit + 4 * (toRaw t).1.length + (toRaw t).2.length + inputMetric t + 12
  let fac : ℕ := 60 + R.code.factor + outOvh * wOut.factor * (R.code.factor + 3) + 10
  let Wphys (t : Trial α r) : ℕ :=
    R.code.range.eval (W0 t) (R.plan.cost (toRaw t)) + fac * baseCost t + 2 * (toRaw t).1.length + 10
  have hGrowth_W0 : Growth W0 := by
    have h2 : Growth (fun t : Trial α r => (toRaw t).1.length) :=
      Growth.of_le (g := fun t : Trial α r => inputMetric t) (fun t => by
        dsimp only [toRaw]
        have h := length_le_inputMetric t
        rw [trial_encode_eq, List.length_append] at h; omega)
    have h3 : Growth (fun t : Trial α r => (toRaw t).2.length) :=
      Growth.of_le (g := fun t : Trial α r => inputMetric t) (fun t => by
        dsimp only [toRaw]
        have h := length_le_inputMetric t
        rw [trial_encode_eq, List.length_append, encode_list_nat, List.length_cons] at h; omega)
    unfold W0
    infer_instance
  have hGrowth_range : Growth (fun t : Trial α r => R.code.range.eval (W0 t) (R.plan.cost (toRaw t))) := by
    have hRc : Growth (fun t : Trial α r => R.plan.cost (toRaw t)) :=
      Growth.of_le (g := baseCost) (fun t => by unfold baseCost; omega)
    exact R.code.range.small hGrowth_W0 hRc
  have hGrowth_Wphys : Growth Wphys := by
    have h2 : Growth (fun t : Trial α r => (toRaw t).1.length) :=
      Growth.of_le (g := fun t : Trial α r => inputMetric t) (fun t => by
        dsimp only [toRaw]
        have h := length_le_inputMetric t
        rw [trial_encode_eq, List.length_append] at h; omega)
    unfold Wphys
    infer_instance
  have hreal : AlgoIR.Realizes prog
      ⟨fun (t : Trial α r) (y : Output) => y = f (toRaw t)⟩
      Wphys (fun t => fac * baseCost t) := by
    intro t
    set raw := (toRaw t).1
    set bits := (toRaw t).2
    have hraw_eq : raw = Code.encode (Value := ℕ) (PublicInput.encode t.input) := rfl
    have hbits_eq : bits = (List.ofFn t.bits).map Fin.val := rfl
    have hvals1 : ∀ v ∈ raw, v < W0 t := fun v hv => by
      have h := le_inputMetric t (by rw [trial_encode_eq]; exact List.mem_append_left _ hv)
      unfold W0; omega
    have hvals2 : ∀ v ∈ Code.encode (Value := ℕ) bits, v < W0 t := fun v hv => by
      have h := le_inputMetric t (by rw [trial_encode_eq]; exact List.mem_append_right _ hv)
      unfold W0; omega
    obtain ⟨tMid, kLoad, hLoad, hkLoad, hHeapMid, sLog, hResLog, hViewMid⟩ :=
      loadRawTrial_sound (W := W0 t) (limit := R.limit) (PublicInput.encode t.input) bits
        (by unfold W0; omega) hvals1 hvals2
        (by
          have h1 : (Code.encode (Value := ℕ) (PublicInput.encode t.input)).length = (toRaw t).1.length := rfl
          have h2 : bits.length = (toRaw t).2.length := rfl
          unfold W0; omega)
    obtain ⟨y, kPlan, hPlanRun, rfl, hkPlan⟩ := R.plan.correct (raw, bits)
    obtain ⟨sEnd, kBody, hBodyRun, hResEnd, hkBody⟩ := R.code.sound hPlanRun hResLog
    have hmono := R.code.range.mono (le_refl (W0 t)) hkPlan
    have hResEnd' := hResEnd.widen hmono
    have hblank : { sEnd with outStream := [] } = sEnd := by rw [← hResEnd'.output]
    obtain ⟨sOut, kWrite, hWriteExec, hkWrite, hOutIn, hOutStream, hResOut⟩ :=
      wOut.sound (x := f (raw, bits)) (st := sEnd) (by rw [hblank]; exact hResEnd')
    have hWriteRun := Run.direct hWriteExec
      (show sEnd.heap.length = Layout.count (A := Output) by rw [hResEnd'.heap, Layout.blocks])
      (show sOut.heap.length = Layout.count (A := Output) by rw [show sOut.heap = Layout.arrays (f (raw, bits)) from hResOut.heap, Layout.blocks])
    have hSeqRun := (hBodyRun.widen hmono).seq hWriteRun
    have hheap_sLog : heapWords sLog.heap ≤ raw.length + bits.length + 2 := by
      have h1 : sLog.heap = Layout.arrays (raw, bits) := hResLog.heap
      rw [h1]
      change heapWords [raw.toArray, bits.toArray] ≤ _
      simp [heapWords]; omega
    have hheap_sEnd : heapWords sEnd.heap ≤ (raw.length + bits.length + 2) + kBody := by
      have hw1 := hBodyRun.words
      omega
    have hkWrite_bound : kWrite ≤ wOut.factor * ((raw.length + bits.length + 2) + kBody + 1) :=
      hkWrite.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hheap_sEnd 1))
    have hLoadW : Exec [] (Wphys t) loadRawTrialStmt
        ⟨Env.empty, [], Code.encode (Value := ℕ) t, []⟩ tMid kLoad := by
      have hW0_le : W0 t ≤ Wphys t :=
        (R.code.range.covers (W0 t) (R.plan.cost (toRaw t))).trans (by unfold Wphys; omega)
      exact widen_exec hLoad hW0_le
    have hCost_total : kLoad + (kBody + outOvh * kWrite) ≤ fac * baseCost t := by
      have hkB : kBody ≤ R.code.factor * R.plan.cost (toRaw t) :=
        hkBody.trans (Nat.mul_le_mul_left _ hkPlan)
      have h1 : (raw.length + bits.length + 2) + kBody + 1 ≤
          (R.code.factor + 3) * baseCost t := by
        have hbc : baseCost t = R.plan.cost (toRaw t) + raw.length + bits.length + 1 := rfl
        have := Nat.mul_le_mul_right (R.plan.cost (toRaw t)) (show R.code.factor ≤ R.code.factor + 3 by omega)
        nlinarith only [hkB, hbc]
      have h2 : outOvh * kWrite ≤ outOvh * wOut.factor * (R.code.factor + 3) * baseCost t := by
        calc outOvh * kWrite
            ≤ outOvh * (wOut.factor * ((raw.length + bits.length + 2) + kBody + 1)) :=
              Nat.mul_le_mul_left _ hkWrite_bound
          _ = (outOvh * wOut.factor) * ((raw.length + bits.length + 2) + kBody + 1) := by ring
          _ ≤ (outOvh * wOut.factor) * ((R.code.factor + 3) * baseCost t) :=
              Nat.mul_le_mul_left _ h1
          _ = outOvh * wOut.factor * (R.code.factor + 3) * baseCost t := by ring
      have hbc : baseCost t = R.plan.cost (toRaw t) + raw.length + bits.length + 1 := rfl
      have h3 : kLoad ≤ 60 * baseCost t := by
        change kLoad ≤ 60 * (raw.length + bits.length + 1) at hkLoad
        omega
      have h4 : kBody ≤ R.code.factor * baseCost t := hkB.trans (Nat.mul_le_mul_left _ (by omega))
      unfold fac
      nlinarith only [h2, h3, h4]
    have hSpace : tMid.heap.length + (kBody + outOvh * kWrite) < Wphys t := by
      change tMid.heap.length ≤ 2 * raw.length + 4 at hHeapMid
      change tMid.heap.length + (kBody + outOvh * kWrite) <
        R.code.range.eval (W0 t) (R.plan.cost (raw, bits)) + fac * baseCost t + 2 * raw.length + 10
      omega
    have hV_gt1 : 1 < Wphys t := by unfold Wphys; omega
    have hV_ge : R.code.range.eval (W0 t) (R.plan.cost (raw, bits)) ≤ Wphys t := by
      change R.code.range.eval (W0 t) (R.plan.cost (raw, bits)) ≤
        R.code.range.eval (W0 t) (R.plan.cost (raw, bits)) + fac * baseCost t + 2 * raw.length + 10
      omega
    have hViewMid' : View sLog.heap.length sLog tMid := by
      have hsLog_len : sLog.heap.length = 2 := by
        rw [hResLog.heap]; rfl
      simpa only [hsLog_len] using hViewMid
    obtain ⟨tFinal, kExec, hExecSeq, hViewFinal, _, hkExec⟩ :=
      hSeqRun.exec (V := Wphys t) hV_gt1 hV_ge hViewMid' hSpace
    have hFull : Exec [] (Wphys t) prog.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) t, []⟩ tFinal (kLoad + kExec) :=
      Exec.seq hLoadW hExecSeq
    have hExec_bound : kLoad + kExec ≤ fac * baseCost t := by
      change kExec ≤ kBody + outOvh * kWrite at hkExec
      omega
    refine ⟨f (raw, bits), tFinal, kLoad + kExec, hFull, hExec_bound,
      hViewFinal.input.trans (hOutIn.trans hResEnd'.input), ?_, rfl⟩
    rw [hViewFinal.output, hOutStream, hResEnd'.output, List.nil_append]
    rfl
  have hcert : MachineKit.Portable.Certificate prog
      ⟨fun (t : Trial α r) (y : Output) => y = f (toRaw t)⟩ baseCost :=
    ⟨rawEmitProg_wf R, Wphys, fun t => fac * baseCost t, fac,
      fun t => by unfold Wphys; omega,
      Growth.combine (f := Wphys) (g := fun t => fac * baseCost t),
      hreal, fun _ => le_rfl⟩
  exact hcert.word (wordArithmetic_supported _)

/-- Package any compiled `VerifiedRegion (f : List ℕ × List ℕ → Output)` with soundness,
bad-tape coverage, failure probability, near-linear work, and logarithmic word metric into
a `Word.Witness α accepts a`. -/
theorem witnessOfPublicRegion {α : Type} [PublicInput α]
    {accepts : α → Output → Prop} {a : ℕ}
    (bits : Budget) (f : List ℕ × List ℕ → Output) (R : VerifiedRegion f)
    (bad : Trial α bits.eval → Prop)
    (hacc : ∀ t : Trial α bits.eval,
      let y := f (Code.encode (Value := ℕ) (PublicInput.encode t.input),
        (List.ofFn t.bits).map Fin.val)
      y.1 = 1 → accepts t.input y)
    (hcov : ∀ t : Trial α bits.eval,
      let y := f (Code.encode (Value := ℕ) (PublicInput.encode t.input),
        (List.ofFn t.bits).map Fin.val)
      y.1 ≠ 1 → y.1 = 0 ∧ bad t)
    (hrare : ∀ x : α, failureProbability bad x ≤ 1 / (PublicInput.R x : ℚ) ^ a)
    (C_cost d_cost : ℕ)
    (hcost : ∀ t : Trial α bits.eval,
      let raw := Code.encode (Value := ℕ) (PublicInput.encode t.input)
      let xs := (List.ofFn t.bits).map Fin.val
      R.plan.cost (raw, xs) + raw.length + xs.length + 1 ≤
        C_cost * PublicInput.size t.input * logScale t.input ^ d_cost)
    (C_met : ℕ)
    (hmet : ∀ t : Trial α bits.eval, inputMetric t ≤ 2 ^ (C_met * logScale t.input)) :
    Nonempty (Witness α accepts a) := by
  letI := R.growth
  let time : Budget :=
    ⟨max bits.factor (3 * C_cost), max bits.degree d_cost⟩
  have hlog1 : ∀ x : α, 1 ≤ logScale x := fun x => by unfold logScale; omega
  have hbits_le : ∀ x : α, bits.eval x ≤ time.eval x := fun x => by
    unfold Budget.eval time
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (le_max_left _ _))
      (Nat.pow_le_pow_right (hlog1 x) (le_max_left _ _))
  have htime_dom : ∀ t : Trial α bits.eval,
      MachineKit.Control.total R.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode t.input),
        (List.ofFn t.bits).map Fin.val) ≤ time.eval t.input := fun t => by
    set raw := Code.encode (Value := ℕ) (PublicInput.encode t.input)
    set xs := (List.ofFn t.bits).map Fin.val
    have hwords : (MachineKit.Control.words (raw, xs)).length = raw.length + xs.length + 2 := by
      change (Code.encode (Value := ℕ) raw ++ Code.encode (Value := ℕ) xs).length = _
      have hl : ∀ l : List ℕ, (Code.encode (Value := ℕ) l).length = l.length + 1 := fun l => by
        change ([l.length] ++ l.flatMap (fun w => [w])).length = l.length + 1; simp
      rw [List.length_append, hl raw, hl xs]; omega
    have htot : MachineKit.Control.total R.plan.cost (raw, xs) ≤
        3 * (R.plan.cost (raw, xs) + raw.length + xs.length + 1) := by
      unfold MachineKit.Control.total; rw [hwords]; omega
    calc MachineKit.Control.total R.plan.cost (raw, xs)
        ≤ 3 * (R.plan.cost (raw, xs) + raw.length + xs.length + 1) := htot
      _ ≤ 3 * (C_cost * PublicInput.size t.input * logScale t.input ^ d_cost) :=
          Nat.mul_le_mul_left 3 (hcost t)
      _ = (3 * C_cost) * PublicInput.size t.input * logScale t.input ^ d_cost := by ring
      _ ≤ time.factor * PublicInput.size t.input * logScale t.input ^ time.degree :=
          Nat.mul_le_mul
            (Nat.mul_le_mul_right _ (le_max_right _ _))
            (Nat.pow_le_pow_right (hlog1 t.input) (le_max_right _ _))
  exact ⟨{
    time := time
    bits := bits
    bad := bad
    run := f
    pSol := R.code.program
    solBudget := MachineKit.Control.total R.plan.cost
    cert := R.code.certificate R.plan.correct
    halts := htime_dom
    accepted := hacc
    coverage := hcov
    rare := hrare
    bits_le := hbits_le
  }⟩

end BlockFlow.Word.Applications.High.RawLoader
