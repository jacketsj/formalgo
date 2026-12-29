import MachineKit.Output
import MachineKit.WriteList

/-! Direct output of a variable contiguous word-array slice. Endpoints are
clamped before emitting the length and scanning the requested payload. -/
namespace MachineKit.Control
open Formalgo.Lib.IR Layout

/-- The ordinary list writer's payload loop can stop before the end of its
owned block. Its index starts after an arbitrary preceding prefix. -/
private theorem sliceLoop_run {W b d t : Nat} {xs : List Nat}
    (hb : b < t) (hd : d < W) (hw : 1 < W) (hlen : xs.length < W)
    (hv : ∀ v ∈ xs, v < W) (pre rest suffix : List Nat) (hsplit : xs = pre ++ rest ++ suffix)
    (st : State) (hcounter : st.env t = pre.length)
    (hsize : st.env b = pre.length + rest.length) (harr : st.heap[d]? = some xs.toArray) :
    ∃ out, Exec [] W (listLoop b d t) st out (4 * rest.length + 1) ∧
      out.inStream = st.inStream ∧ out.outStream = st.outStream ++ rest ∧
      out.heap = st.heap ∧ ∀ i < t, out.env i = st.env i := by
  have hstop : pre.length + rest.length < W := by
    have he := congrArg List.length hsplit
    simp only [List.length_append] at he
    omega
  induction rest generalizing pre st with
  | nil =>
    have hp : pre.length < W := by simpa using hstop
    have hguard : evalExpr W st.env (.bin .less (.var t) (.var b)) = some 0 := by
      simp [evalExpr, evalBinOp, hcounter, hsize, hp, hw]
    exact ⟨st, Exec.whileFalse hguard, rfl, by simp, rfl, fun _ _ => rfl⟩
  | cons v rest ih =>
    have hp : pre.length < W := by omega
    have hnext : pre.length + 1 < W := by simp only [List.length_cons] at hstop; omega
    have hlt : pre.length < pre.length + (v :: rest).length := by simp
    have hx : v < W := hv v (by rw [hsplit]; simp)
    have hget : xs[pre.length]? = some v := by
      rw [hsplit, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hidx : pre.length < xs.toArray.size := by
      simpa using (List.getElem?_eq_some_iff.mp hget).1
    have hvalue : xs.toArray[pre.length] = v := by
      simpa using (List.getElem?_eq_some_iff.mp hget).2
    let loaded := { st with env := st.env.set (t + 1) v }
    let written := { loaded with outStream := st.outStream ++ [v] }
    let next := { written with env := written.env.set t (pre.length + 1) }
    have hguard : evalExpr W st.env (.bin .less (.var t) (.var b)) = some 1 := by
      simp only [List.length_cons] at hstop hsize hlt
      simp [evalExpr, evalBinOp, hcounter, hsize, hp, hstop, hlt, hw]
    have hload : Exec [] W (.load (t + 1) (.lit d) (.var t)) st loaded 1 := by
      have he := Exec.load (procs := []) (W := W) (dst := t + 1) (blkE := .lit d)
        (idxE := .var t) st (by simp [evalExpr, hd]) (by simp [evalExpr, hcounter, hp])
        harr hidx (by rw [hvalue]; exact hx)
      simpa only [hvalue, loaded] using he
    have hwrite : Exec [] W (.writeOut (.var (t + 1))) loaded written 1 :=
      Exec.writeOut loaded (by simp [loaded, evalExpr, hx])
    have hinc : Exec [] W (.setVar t (.bin .add (.var t) (.lit 1))) written next 1 := by
      apply Exec.setVar
      simp [written, loaded, evalExpr, evalBinOp, hcounter, hp, hw, hnext]
    have hbnext : next.env b = (pre ++ [v]).length + rest.length := by
      simp [next, written, loaded, Env.set_ne _ _ (Nat.ne_of_lt hb),
        Env.set_ne _ _ (by omega : b ≠ t + 1), hsize]
      omega
    obtain ⟨out, hr, hi, ho, hh, hf⟩ := ih (pre ++ [v])
      (by simpa [List.append_assoc] using hsplit) next (by simp [next]) hbnext harr (by
        simp only [List.length_append, List.length_cons, List.length_nil] at *
        omega)
    have hrun : Exec [] W (listLoop b d t) st out (1 + (1 + (1 + 1)) + (4 * rest.length + 1)) :=
      Exec.whileTrue hguard (by decide : 1 ≠ 0) (Exec.seq hload (Exec.seq hwrite hinc)) hr
    refine ⟨out, ?_, hi, ?_, hh, ?_⟩
    · convert hrun using 1
      simp [Nat.mul_succ]
      omega
    · simpa [next, written, List.append_assoc] using ho
    · intro j hj
      rw [hf j hj]
      simp [next, written, loaded, Env.set_ne _ _ (Nat.ne_of_lt hj),
        Env.set_ne _ _ (by omega : j ≠ t + 1)]

/-- Clamping both endpoints, and taking the maximum with the start, yields
the total drop/take semantics including empty and reversed intervals. -/
theorem clamp_slice {A : Type} (xs : List A) (lo hi : Nat) :
    (xs.drop lo).take (hi - lo) =
      (xs.drop (min lo xs.length)).take
        (max (min lo xs.length) (min hi xs.length) - min lo xs.length) := by
  conv_lhs => rw [List.take_eq_take_min, List.length_drop, List.drop_eq_drop_min]
  congr 1
  omega

private theorem words_list (xs : List Nat) : words xs = xs.length :: xs := by
  change xs.length :: xs.flatMap (fun x => [x]) = xs.length :: xs
  simp

namespace Output
variable {S : Type} [Layout S] {limit : Nat} {left right : S → Nat} {xs : S → List Nat}

/-- Emit a checked word interval and a caller-specified header. The encoding
law may describe an array of words or any fixed-width records on that array. -/
def wordInterval {B : Type} [Formalgo.Code B Nat] {header : S → Nat} {f : S → B}
    (lo : Scalar (ready S limit) left) (hi : Scalar (ready S limit) right)
    (count : Scalar (ready S limit) header) (array : Field (ready S limit) xs)
    (ordered : ∀ x, left x ≤ right x) (bounded : ∀ x, right x ≤ (xs x).length)
    (encoding : ∀ x, words (f x) = header x :: ((xs x).drop (left x)).take (right x - left x)) :
    Output limit f :=
  let es := [hi.expr, count.expr, lo.expr]
  let b := max (width (A := S)) (max hi.expr.maxVar (max count.expr.maxVar lo.expr.maxVar))
  { stmt := .seq (moveSpan b es) (.seq (.writeOut (.var (b + 1))) (listLoop b array.block (b + 2)))
    formed := ⟨moveSpan_wf _ _, trivial, listLoop_wf _ _ _⟩
    factor := 4
    sound := by
      intro W x st hr
      let l := left x
      let r := right x
      let selected := ((xs x).drop l).take (r - l)
      let pre := (xs x).take l
      let suffix := ((xs x).drop l).drop (r - l)
      have hlr : l ≤ r := ordered x
      have hrlen : r ≤ (xs x).length := bounded x
      have hl : l ≤ (xs x).length := hlr.trans hrlen
      have hlen : (xs x).length < W := array.size.bound hr
      have harr : st.heap[array.block]? = some (xs x).toArray :=
        array.lookup (st := {st with outStream := []}) hr
      have hd : array.block < W := ((List.getElem?_eq_some_iff.mp harr).1).trans hr.space
      have hv : ∀ v ∈ xs x, v < W := fun v h =>
        hr.bounded (xs x).toArray (List.mem_of_getElem? harr) v (by simpa using h)
      have hsplit : xs x = pre ++ selected ++ suffix := by
        simp [pre, selected, suffix, List.append_assoc]
      have hpre : pre.length = l := by simp [pre, List.length_take, Nat.min_eq_left hl]
      have hselected : selected.length = r - l := by
        simp only [selected, List.length_take, List.length_drop]
        exact Nat.min_eq_left (by omega)
      have he : evalExprs W st.env es = some [r, header x, l] := by
        simp [es, evalExprs, hi.sound hr, count.sound hr, lo.sound hr, l, r]
      have hmax : ∀ e ∈ es, e.maxVar ≤ b := by
        intro e he
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> dsimp [b] <;> omega
      obtain ⟨mid, hm, hspan, hmi, hmh, hmo, hmf⟩ := moveSpan_run (st := st) he hmax
      obtain ⟨hend, ht⟩ := Span.cons.mp hspan
      obtain ⟨hcount, hs⟩ := Span.cons.mp ht
      have hstart := Span.singleton.mp hs
      let written := { mid with outStream := mid.outStream ++ [header x] }
      have hwrite : Exec [] W (.writeOut (.var (b + 1))) mid written 1 :=
        Exec.writeOut mid (by simp [evalExpr, hcount, count.bound hr])
      obtain ⟨out, hrun, hi, ho, hh, hf⟩ :=
        sliceLoop_run (b := b) (t := b + 2) (by omega) hd hr.one hlen hv pre selected suffix
          hsplit written (by simpa only [written, hpre] using hstart)
          (by change mid.env b = _; rw [hend, hpre, hselected]; omega)
          (by change mid.heap[array.block]? = _; rw [hmh]; exact harr)
      refine ⟨out, _, Exec.seq hm (Exec.seq hwrite hrun), ?_, hi.trans hmi, ?_, ?_⟩
      · have hstorage : (xs x).length + 1 ≤ heapWords st.heap := by
          obtain ⟨l, r, _, hheap⟩ := array.buffers hr
          change st.heap = l ++ [(xs x).toArray] ++ r at hheap
          rw [hheap]
          simp only [heapWords, List.map_append, List.sum_append, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, List.size_toArray]
          omega
        have hsub : selected.length ≤ (xs x).length := by
          have hh := congrArg List.length hsplit
          simp only [List.length_append] at hh
          omega
        change 4 + (1 + (4 * selected.length + 1)) ≤ 4 * (heapWords st.heap + 1)
        omega
      · rw [ho, show written.outStream = mid.outStream ++ [header x] from rfl, hmo,
          List.append_assoc, encoding x]
        rfl
      · have hheap : out.heap = st.heap := hh.trans hmh
        refine ⟨hr.room, hi.trans (hmi.trans hr.input), rfl, hheap.trans hr.heap,
          ?_, ?_, hr.fits, ?_⟩
        · change out.heap.length < W
          rw [hheap]
          exact hr.space
        · change Bounded W out.heap
          rw [hheap]
          exact hr.bounded
        · intro i hi
          rw [length] at hi
          have hib : i < b := hi.trans_le (le_max_left _ _)
          exact (hf i (by omega)).trans
            ((hmf i (Or.inl hib)).trans (hr.values i (by rwa [length]))) }


/-- Write the encoded contiguous interval of an owned list. Computing
endpoints uses only scratch registers; no payload is copied to temporary storage. -/
def slice (lo : Scalar (ready S limit) left) (hi : Scalar (ready S limit) right)
    (array : Field (ready S limit) xs) :
    Output limit (fun x => ((xs x).drop (left x)).take (right x - left x)) :=
  let start := lo.min array.size (fun r => r.one)
  let finish := start.max (hi.min array.size (fun r => r.one)) (fun r => r.one)
  let count := finish.subOfLe start (fun _ => le_max_left _ _)
  wordInterval start finish count array (fun _ => le_max_left _ _)
    (fun _ => max_le (min_le_right _ _) (min_le_right _ _)) (by
      intro x
      rw [words_list, clamp_slice]
      congr 1
      simp only [List.length_take, List.length_drop]
      omega)

end Output

abbrev Field.sliceOutput {S : Type} [Layout S] {limit : Nat} {left right : S → Nat}
    {xs : S → List Nat} := @Output.slice S _ limit left right xs

end MachineKit.Control
