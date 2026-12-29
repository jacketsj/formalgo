import Engine.Library.UnionFindWords.Table

/-! The physical self-parent table agrees with the optional-parent
source union-by-size table. The capped write is exact whenever the
source union is valid. Every bounded parent walk follows the same
pointer sequence. -/
namespace Engine.Library.UnionFindWords
open Engine Engine.Library

variable {n : Nat}

def pack (s : UnionFind.State n) : Table :=
  (List.ofFn (fun v : Fin n => (s.parent v).val),List.ofFn s.size)

@[simp] theorem parent_pack (s : UnionFind.State n) (v : Fin n) :
    parent (pack s) v.val=(s.parent v).val := by
  simp [parent,pack,Coordinates.read,v.isLt]

@[simp] theorem size_pack (s : UnionFind.State n) (v : Fin n) :
    size (pack s) v.val=s.size v := by
  simp [size,pack,Coordinates.read,v.isLt]

theorem start_pack (n : Nat) : start n=pack (UnionFind.start n) := by
  unfold start pack
  apply Prod.ext
  · apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  · apply List.ext_getElem
    · simp
    · intro i hi hj
      simp

theorem startPlan_cost (n : Nat) : startPlan.cost n=4*n+6 := by
  change n+1+(2*n+3)+1+(((List.range n).map (fun i => i)).length+1)=_
  simp
  omega

theorem roots_pack (s : UnionFind.State n) (k : Nat) (u v : Fin n) :
    roots (k,n,pack s,u.val,v.val)=((s.parent^[k] u).val,(s.parent^[k] v).val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold roots at ih ⊢
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,advance] at *
    change (parent (pack s) ((List.range k).foldl
      (advance (k,n,pack s,u.val,v.val)) (u.val,v.val)).1,
      parent (pack s) ((List.range k).foldl
      (advance (k,n,pack s,u.val,v.val)) (u.val,v.val)).2)=_
    rw [ih,parent_pack,parent_pack,Function.iterate_succ_apply',Function.iterate_succ_apply']

theorem link_pack (s : UnionFind.State n) (a b : Fin n) (h : s.size b+s.size a ≤ n) :
    link n (pack s) a.val b.val=pack (s.link a b) := by
  apply Prod.ext
  · apply Coordinates.ext (n := n) (by simp [link,pack]) (by simp [pack])
    funext v
    change Coordinates.vector n ((pack s).1.set a.val b.val) v=parent (pack (s.link a b)) v.val
    rw [parent_pack,Coordinates.vector_set (by simp [pack]),UnionFind.State.link_parent]
    split <;> simp [*,Coordinates.vector,pack,Coordinates.read,v.isLt]
  · apply Coordinates.ext (n := n) (by simp [link,pack]) (by simp [pack])
    funext v
    change Coordinates.vector n ((pack s).2.set b.val (min n (size (pack s) b.val+size (pack s) a.val))) v=size (pack (s.link a b)) v.val
    rw [size_pack (s.link a b) v,Coordinates.vector_set (by simp [pack]),UnionFind.State.link_size,
      size_pack s b,size_pack s a,min_eq_right h]
    split <;> simp [*,Coordinates.vector,pack,Coordinates.read,v.isLt]

/-- Exact output of the physical union on a valid source table. -/
theorem join_pack {s : UnionFind.State n} (hs : UnionFind.Valid s) (u v : Fin n) :
    join (UnionFind.findLimit n,n,pack s,u.val,v.val)=
      (pack (s.join u v).state,if (s.join u v).merged then 1 else 0) := by
  unfold join
  rw [roots_pack]
  let a := s.find u
  let b := s.find v
  have ha := hs.find_root u
  have hb := hs.find_root v
  change attach ((UnionFind.findLimit n,n,pack s,u.val,v.val),a.val,b.val)=_
  unfold attach UnionFind.State.join UnionFind.State.joinRoots
  change (if a.val=b.val then (pack s,0)
    else if size (pack s) a.val ≤ size (pack s) b.val then (link n (pack s) a.val b.val,1)
    else (link n (pack s) b.val a.val,1))=_
  rw [size_pack,size_pack]
  by_cases he : a=b
  · simp [he,a,b]
  · have hv : a.val≠b.val := fun e => he (Fin.ext e)
    rw [if_neg hv,if_neg he]
    by_cases hz : s.size a ≤ s.size b
    · rw [if_pos hz,if_pos hz]
      have hh := (hs.link ha hb he hz).size_le b
      rw [UnionFind.State.link_size,if_pos rfl] at hh
      exact congrArg (fun t => (t,1)) (link_pack s a b hh)
    · rw [if_neg hz,if_neg hz]
      have hh := (hs.link hb ha (Ne.symm he) (Nat.le_of_not_ge hz)).size_le a
      rw [UnionFind.State.link_size,if_pos rfl] at hh
      exact congrArg (fun t => (t,1)) (link_pack s b a hh)

end Engine.Library.UnionFindWords
