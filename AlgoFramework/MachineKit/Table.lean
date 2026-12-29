import MachineKit.Field

/-! Constant-cost access to any list of words stored in a layout. Out-of-range
reads return zero and out-of-range writes preserve the represented state. -/
namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout

/-- A singleton slice identifies the block at its offset. -/
theorem Slice.singleton {base : Nat} {a : Array Nat} {whole : FullHeap}
    (h : Slice base [a] whole) : whole[base]? = some a := by
  obtain ⟨l, r, hl, rfl⟩ := h
  subst base
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
  simp

namespace Field
variable {A : Type} [Layout A] {limit : Nat} {xs : A → List Nat}
  {i v : A → Nat}

/-- A list field is represented by a single block. -/
theorem lookup (r : Field (ready A limit) xs) {W x st}
    (hr : ready A limit W x st) : st.heap[r.block]? = some (xs x).toArray :=
  Slice.singleton (r.buffers hr)

private theorem appendNat {W : Nat} {x : A} {st : State}
    (hr : Resident limit W x st) {v : Nat} (hv : v < W) :
    Resident limit W (x, v) { st with env := st.env.set (width (A := A)) v } := by
  refine ⟨hr.room, hr.input, hr.output, ?_, hr.space, hr.bounded, ?_, ?_⟩
  · change st.heap = arrays x ++ []
    simpa only [List.append_nil] using hr.heap
  · intro n hn
    change n ∈ fields x ++ [v] at hn
    rcases List.mem_append.mp hn with hm | hm
    · exact hr.fits n hm
    · simpa using (List.mem_singleton.mp hm) ▸ hv
  · have hs : Span 0 (fields x ++ [v]) (st.env.set (width (A := A)) v) := by
      refine Span.append.mpr ⟨?_, ?_⟩
      · intro j hj
        have hlt : j < width (A := A) := by simpa only [length] using hj
        simpa only [Nat.zero_add, Env.set_ne _ _ (Nat.ne_of_lt hlt)] using hr.values j hj
      · rw [Nat.zero_add, length, Span.singleton, Env.set_self]
    intro j hj
    change st.env.set (width (A := A)) v j = (fields x ++ [v])[j]
    simpa only [Nat.zero_add] using hs j hj

/-- Read a list entry, preserving the original state and appending the result. -/
def readFrom {R : Rep A} (r : Field (ready A limit) xs) (index : Scalar R i)
    (pre : ∀ {W x st}, R W x st → Resident limit W x st) :
    Code (Kernel.act (fun x => (x, ((xs x)[i x]?).getD 0)))
      R (ready (A × Nat) limit) := by
  let guard := index.lt (r.size.weaken pre) (fun h => (pre h).one)
  refine Code.act _ (.ifThenElse guard.expr
    (.load (width (A := A)) (.lit r.block) index.expr)
    (.setVar (width (A := A)) (.lit 0))) ⟨trivial, trivial⟩ 2 ?_
  intro W x st h
  have hr := pre h
  obtain ⟨test, ht, hg⟩ := guard.sound h
  by_cases hi : i x < (xs x).length
  · have hb := r.lookup hr
    have hmem : (xs x).toArray ∈ st.heap := List.mem_of_getElem? hb
    have hblock : r.block < W := ((List.getElem?_eq_some_iff.mp hb).1).trans hr.space
    have hidx : i x < (xs x).toArray.size := by simpa using hi
    have hv : (xs x).toArray[i x] < W := by
      apply hr.bounded _ hmem
      simp [List.getElem_mem hi]
    let out := { st with env := st.env.set (width (A := A)) (xs x).toArray[i x] }
    have hload : Exec [] W (.load (width (A := A)) (.lit r.block) index.expr) st out 1 :=
      Exec.load st (by simp [evalExpr, hblock]) (index.sound h) hb hidx hv
    refine ⟨out, 2, Exec.ifTrue ht (hg.mpr hi) hload, ?_, by decide⟩
    simpa [out, List.getElem?_eq_getElem hi] using appendNat hr hv
  · have hz : test = 0 := by
      by_contra hn
      exact hi (hg.mp hn)
    have hv : 0 < W := hr.literal (Nat.zero_le _)
    let out := { st with env := st.env.set (width (A := A)) 0 }
    have hset : Exec [] W (.setVar (width (A := A)) (.lit 0)) st out 1 :=
      Exec.setVar st (by simp [evalExpr, hv])
    refine ⟨out, 2, Exec.ifFalse (hz ▸ ht) hset, ?_, by decide⟩
    simpa [out, List.getElem?_eq_none (Nat.le_of_not_gt hi)] using appendNat hr hv

/-- Read using an index already evaluated within the original cap. -/
def read (r : Field (ready A limit) xs) (index : Scalar (ready A limit) i) :
    Code (Kernel.act (fun x => (x, ((xs x)[i x]?).getD 0)))
      (ready A limit) (ready (A × Nat) limit) :=
  r.readFrom index id

private theorem boundedSet {W b : Nat} {heap : FullHeap} {xs : List Nat} {i v : Nat}
    (hbound : Bounded W heap) (hb : heap[b]? = some xs.toArray) (hv : v < W) :
    Bounded W (heap.set b (xs.set i v).toArray) := by
  intro a ha n hn
  rcases List.mem_or_eq_of_mem_set ha with ha | rfl
  · exact hbound a ha n hn
  · have hm : n ∈ xs.set i v := by simpa using hn
    rcases List.mem_or_eq_of_mem_set hm with hm | rfl
    · exact hbound xs.toArray (List.mem_of_getElem? hb) n (by simpa using hm)
    · exact hv

private theorem replaceHeap {W : Nat} {x y : A} {st : State} {heap : FullHeap}
    (hr : Resident limit W x st) (hfields : fields y = fields x)
    (hheap : heap = arrays y) (hspace : heap.length < W) (hbound : Bounded W heap) :
    Resident limit W y { st with heap := heap } := by
  refine ⟨hr.room, hr.input, hr.output, hheap, hspace, hbound, ?_, ?_⟩
  · simpa only [hfields] using hr.fits
  · intro j hj
    simpa only [hfields] using hr.values j (by simpa only [hfields] using hj)

/-- Write to one list field, with a proof that the abstract update changes
exactly that block and preserves the local fields. -/
def writeFrom {R : Rep A} (r : Field (ready A limit) xs) (index : Scalar R i)
    (value : Scalar R v) (pre : ∀ {W x st}, R W x st → Resident limit W x st) (f : A → A)
    (fields : ∀ x, Layout.fields (f x) = Layout.fields x)
    (arrays : ∀ x, Layout.arrays (f x) =
      (Layout.arrays x).set r.block ((xs x).set (i x) (v x)).toArray) :
    Code (Kernel.act f) R (ready A limit) := by
  let guard := index.lt (r.size.weaken pre) (fun h => (pre h).one)
  refine Code.act f (.ifThenElse guard.expr (.store (.lit r.block) index.expr value.expr) .skip)
    ⟨trivial, trivial⟩ 2 ?_
  intro W x st h
  have hr := pre h
  obtain ⟨test, ht, hg⟩ := guard.sound h
  have hb := r.lookup hr
  have hblock : r.block < W := ((List.getElem?_eq_some_iff.mp hb).1).trans hr.space
  by_cases hi : i x < (xs x).length
  · let next := st.heap.set r.block ((xs x).set (i x) (v x)).toArray
    have hstore : Exec [] W (.store (.lit r.block) index.expr value.expr) st
        { st with heap := next } 1 := by
      have he := Exec.store (procs := []) (W := W) (blkE := .lit r.block) (idxE := index.expr)
        (valE := value.expr) st (by simp [evalExpr, hblock]) (index.sound h) (value.sound h)
        hb (by simpa using hi)
      simpa [next, List.set_toArray] using he
    have hheap : next = Layout.arrays (f x) := by rw [arrays x, ← hr.heap]
    refine ⟨_, 2, Exec.ifTrue ht (hg.mpr hi) hstore, ?_, by decide⟩
    exact replaceHeap hr (fields x) hheap (by simpa [next] using hr.space)
      (boundedSet hr.bounded hb (value.bound h))
  · have hz : test = 0 := by
      by_contra hn
      exact hi (hg.mp hn)
    have hheap : st.heap = Layout.arrays (f x) := by
      rw [arrays x, ← hr.heap, List.set_eq_of_length_le (Nat.le_of_not_gt hi)]
      obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.mp hb
      rw [← he, List.set_getElem_self h]
    refine ⟨st, 2, Exec.ifFalse (hz ▸ ht) (Exec.skip st), ?_, by decide⟩
    exact replaceHeap hr (fields x) hheap hr.space hr.bounded

/-- Write using cap-preserving index and value expressions. -/
def write (r : Field (ready A limit) xs) (index : Scalar (ready A limit) i)
    (value : Scalar (ready A limit) v) (f : A → A)
    (fields : ∀ x, Layout.fields (f x) = Layout.fields x)
    (arrays : ∀ x, Layout.arrays (f x) =
      (Layout.arrays x).set r.block ((xs x).set (i x) (v x)).toArray) :
    Code (Kernel.act f) (ready A limit) (ready A limit) :=
  r.writeFrom index value id f fields arrays

end Field
end MachineKit.Control
