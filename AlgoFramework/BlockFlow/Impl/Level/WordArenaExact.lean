import BlockFlow.Impl.Level.WordArena

/-! Exact stable partition of a contiguous vertex arena. The two
write cursors each advance in source order, and entries outside the
selected parent range remain verbatim. -/
namespace BlockFlow.Impl.Level.WordArena
open Engine

def selected (x : Local) (b : Bool) (j : Nat) : List Nat :=
  ((List.range j).filter (fun i => decide (left x i)=b)).map (Coordinates.read x.2.1)

-- Sketch: Append one selected source entry or preserve the old list.
theorem selected_succ (x : Local) (b : Bool) (j : Nat) : selected x b (j+1)=selected x b j++(if decide (left x j)=b then [Coordinates.read x.2.1 j] else []) := by
  simp only [selected,List.range_succ,List.filter_append,List.map_append,List.filter_cons,List.filter_nil,Bool.decide_coe]
  by_cases h : decide (left x j)=b <;> simp [h]

-- Sketch: The left count increments on precisely its stable list's
-- selected entries; the two complementary lengths sum to j.
theorem counts (x : Local) (j : Nat) :
    (List.range j).foldl (countStep x) 0=(selected x true j).length ∧
    (selected x true j).length+(selected x false j).length=j := by
  induction j with
  | zero => simp [selected]
  | succ j ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,countStep,ih.1,selected_succ,selected_succ]
    by_cases h : left x j <;> simp [h,ih.2] <;> omega

-- Sketch: Filtering a growing prefix never removes previously
-- selected entries, so either selected length is monotone.
theorem selected_mono (x : Local) (b : Bool) {j k : Nat} (h : j≤k) : (selected x b j).length≤(selected x b k).length := by
  induction k with
  | zero => have hj : j=0 := by omega
            subst j; exact le_rfl
  | succ k ih =>
    by_cases he : j=k+1
    · simp [he]
    · rw [selected_succ,List.length_append]
      exact (ih (by omega)).trans (Nat.le_add_right ..)

-- Sketch: Replace the first untouched position after an already
-- emitted prefix. The other list segments are unchanged.
theorem write_next (pre emitted slot post : List Nat) (v : Nat) (h : emitted.length<slot.length) :
    (pre++emitted++slot.drop emitted.length++post).set (pre.length+emitted.length) v=
      pre++(emitted++[v])++slot.drop (emitted.length+1)++post := by
  have hd := List.drop_eq_getElem_cons (l := slot) (i := emitted.length) h
  rw [List.append_assoc (pre++emitted) (slot.drop emitted.length) post]
  rw [List.set_append_right _ _ (by simp)]
  simp only [List.length_append,Nat.sub_self,hd,List.cons_append,List.set_cons_zero]
  simp [List.append_assoc]

-- Sketch: The read cursor represents the contiguous slice, when the
-- frame lies within the arena's allocated length.
theorem read_exact (x : Slice) (h : start x.1+len x.1≤x.2.length) : read x=(x.2.drop (start x.1)).take (len x.1) := by
  apply List.ext_getElem
  · simp [read]; omega
  · intro i hi hj
    have hi' : i<len x.1 := by simpa [read] using hi
    have hb : start x.1+i<x.2.length := by omega
    simp [read,cell,Coordinates.read,hb]

-- Sketch: Write invariant with two disjoint slots. At each step the
-- next selected entry replaces the first unused cell of its slot.
-- No other cell changes. At exhaustion both slots are occupied.
theorem partition_exact (x : Input) (h : start x.1.1+len x.1.1≤x.2.length) :
    (partition x).2.2=x.2.take (start x.1.1)++selected x.1 true (len x.1.1)++selected x.1 false (len x.1.1)++x.2.drop (start x.1.1+len x.1.1) := by
  let a := x.1
  let b := start a.1
  let N := len a.1
  let k := count a
  let pre := x.2.take b
  let ls := (x.2.drop b).take k
  let rs := (x.2.drop (b+k)).take (N-k)
  let post := x.2.drop (b+N)
  have hk : k=(selected a true N).length := (counts a N).1
  have hkr : (selected a false N).length=N-k := by have := (counts a N).2; omega
  have hkN : k≤N := count_le a
  have hb : b+N≤x.2.length := h
  have hpre : pre.length=b := by simp [pre]; omega
  have hls : ls.length=k := by simp [ls]; omega
  have hrs : rs.length=N-k := by simp [rs]; omega
  have hbase : x.2=pre++ls++rs++post := by
    have h₁ := List.take_append_drop b x.2
    have h₂ := List.take_append_drop k (x.2.drop b)
    have h₃ := List.take_append_drop (N-k) (x.2.drop (b+k))
    simp only [List.drop_drop] at h₂ h₃
    have hsum : b+k+(N-k)=b+N := by omega
    have hsum' : N-k+(b+k)=b+N := by omega
    rw [hsum] at h₃
    change pre++x.2.drop b=x.2 at h₁
    change ls++x.2.drop (b+k)=x.2.drop b at h₂
    change rs++post=x.2.drop (b+k) at h₃
    rw [← h₁,← h₂,← h₃]
    simp [List.append_assoc]
  let L (j : Nat) := selected a true j
  let R (j : Nat) := selected a false j
  let s (j : Nat) := (List.range j).foldl (step a) (b,b+k,x.2)
  have aux (j : Nat) (hj : j≤N) : s j=(b+(L j).length,b+k+(R j).length,pre++L j++ls.drop (L j).length++R j++rs.drop (R j).length++post) := by
    induction j with
    | zero => simpa [s,L,R,selected] using congrArg (fun aa => (b,b+k,aa)) hbase
    | succ j ih =>
      have hpreL : (L j).length≤k := by rw [hk]; exact selected_mono a true (by omega)
      have hpreR : (R j).length≤N-k := by rw [← hkr]; exact selected_mono a false (by omega)
      have hL : (L (j+1)).length≤k := by rw [hk]; exact selected_mono a true hj
      have hR : (R (j+1)).length≤N-k := by rw [← hkr]; exact selected_mono a false hj
      have hs : s (j+1)=step a (s j) j := by simp [s,List.range_succ,List.foldl_append]
      rw [hs,ih (by omega)]
      by_cases hv : left a j
      · have hleft : L (j+1)=L j++[Coordinates.read a.2.1 j] := by unfold L; rw [selected_succ]; simp [hv]
        have hright : R (j+1)=R j := by unfold R; rw [selected_succ]; simp [hv]
        have hlt : (L j).length<ls.length := by rw [hleft,List.length_append,List.length_singleton] at hL; omega
        rw [hleft,hright]
        simp only [step,hv,if_true,List.length_append,List.length_singleton]
        have he := write_next pre (L j) ls (R j++rs.drop (R j).length++post) (Coordinates.read a.2.1 j) hlt
        rw [hpre] at he
        rw [← Nat.add_assoc]
        congr 2
        simpa only [List.append_assoc] using he
      · have hleft : L (j+1)=L j := by unfold L; rw [selected_succ]; simp [hv]
        have hright : R (j+1)=R j++[Coordinates.read a.2.1 j] := by unfold R; rw [selected_succ]; simp [hv]
        have hlt : (R j).length<rs.length := by rw [hright,List.length_append,List.length_singleton] at hR; omega
        rw [hleft,hright]
        simp only [step,hv,if_false,List.length_append,List.length_singleton]
        have ht : (pre++L j++ls.drop (L j).length).length=b+k := by simp only [List.length_append,List.length_drop,hpre,hls]; omega
        have he := write_next (pre++L j++ls.drop (L j).length) (R j) rs post (Coordinates.read a.2.1 j) hlt
        rw [ht] at he
        rw [← Nat.add_assoc]
        congr 2
  have he := congrArg (fun z : Acc => z.2.2) (aux N le_rfl)
  change (partition x).2.2=pre++L N++R N++post
  rw [show (partition x).2.2=(s N).2.2 from rfl,he]
  have hl : (L N).length=ls.length := hk.symm.trans hls.symm
  have hr : (R N).length=rs.length := hkr.trans hrs.symm
  rw [hl,hr,List.drop_length,List.drop_length]
  simp
end BlockFlow.Impl.Level.WordArena
