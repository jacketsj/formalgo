import Engine.NaturalMassTree
import Mathlib.Tactic

/-! A point change in a complete natural-weight heap. Replacing one leaf
changes every ancestor total by its old/new difference. The public
magnitude guard bounds each finite write even outside the maintained
representation invariant. Exactly h+1 indexed writes are performed. -/

namespace Engine.NaturalMassTree

/-- Node addresses from the start upwards, one per requested level. -/
def ancestors : Nat → Nat → List Nat
  | 0, _ => []
  | h+1, a => a :: ancestors h (a/2)

theorem ancestors_le {h a b : Nat} (hb : b∈ancestors h a) : b≤a := by
  induction h generalizing a with
  | zero => simp [ancestors] at hb
  | succ h ih =>
    simp only [ancestors,List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact le_rfl
    · exact (ih hb).trans (Nat.div_le_self _ _)

theorem ancestors_nodup {h a : Nat} (ha : 2^h≤a) : (ancestors (h+1) a).Nodup := by
  induction h generalizing a with
  | zero => simp [ancestors]
  | succ h ih =>
    have hdiv : 2^h≤a/2 := (Nat.le_div_iff_mul_le (by decide)).2 (by simpa [pow_succ] using ha)
    have hp : 2 ≤ 2^(h+1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ h+1 by omega)
    have ha2 := hp.trans ha
    change (a :: ancestors (h+1) (a/2)).Nodup
    rw [List.nodup_cons]
    refine ⟨?_,ih hdiv⟩
    intro hm
    have he := ancestors_le hm
    omega

/-- One capped, indexed update with the difference in leaf weights. -/
def changeNode (old new cap : Nat) (t : List Nat) (a : Nat) : List Nat :=
  t.set a (min (read t a-old+new) cap)

def refresh (p : Nat × Nat × Nat) (st : List Nat × Nat) : List Nat × Nat :=
  (changeNode p.1 p.2.1 p.2.2 st.1 st.2,st.2/2)

theorem refresh_fold (p : Nat × Nat × Nat) (t : List Nat) (a h : Nat) :
    ((refresh p)^[h] (t,a)).1 = (ancestors h a).foldl (changeNode p.1 p.2.1 p.2.2) t := by
  induction h generalizing t a with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    change ((refresh p)^[h] (changeNode p.1 p.2.1 p.2.2 t a,a/2)).1 = _
    rw [ih]
    rfl

private theorem read_set_same {t : List Nat} {a : Nat} (ha : a<t.length) (v : Nat) :
    read (t.set a v) a = v := by
  unfold read
  rw [List.getD_eq_getElem?_getD,List.getElem?_set_eq_of_lt _ ha]
  rfl

private theorem read_set_other (t : List Nat) {a b : Nat} (hab : a≠b) (v : Nat) :
    read (t.set a v) b = read t b := by
  unfold read
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_set]
  simp [hab,Ne.symm hab]

/-- Exact read-after-path law for a distinct in-bounds path. -/
theorem read_fold_change (old new cap : Nat) (t : List Nat) (path : List Nat) (b : Nat)
    (hd : path.Nodup) (hfit : ∀ a∈path, a<t.length) :
    read (path.foldl (changeNode old new cap) t) b =
      if b∈path then min (read t b-old+new) cap else read t b := by
  induction path generalizing t with
  | nil => simp
  | cons a rest ih =>
    have ha := hfit a (by simp)
    have hr : ∀ c∈rest, c<(changeNode old new cap t a).length := by
      intro c hc
      simpa [changeNode] using hfit c (by simp [hc])
    have hd' := (List.nodup_cons.mp hd)
    rw [List.foldl_cons,ih _ hd'.2 hr]
    by_cases he : a=b
    · subst a
      simp only [List.mem_cons,true_or,if_true,hd'.1,if_false]
      exact read_set_same ha _
    · simp only [List.mem_cons,Ne.symm he,false_or]
      rw [show read (changeNode old new cap t a) b = read t b from read_set_other t he _]

/-- Height, padded leaf count, heap, original unpadded leaf index,
and its replacement weight. -/
abbrev ReplaceInput := Nat × Nat × List Nat × Nat × Nat

def replace (x : ReplaceInput) : List Nat :=
  let a := x.2.1+x.2.2.2.1
  let t := x.2.2.1
  let new := x.2.2.2.2
  let p := (read t a,new,read t 1+new)
  ((refresh p)^[x.1+1] (t,a)).1

/-- On a fitting complete heap, the write affects exactly the ancestors
of the chosen leaf. The cap uses its old root total plus the new leaf
weight. -/
theorem read_replace (x : ReplaceInput) (hN : x.2.1=2^x.1) (hj : x.2.2.2.1<x.2.1)
    (hsize : 2*x.2.1≤x.2.2.1.length) (b : Nat) :
    read (replace x) b = if b∈ancestors (x.1+1) (x.2.1+x.2.2.2.1) then
      min (read x.2.2.1 b-read x.2.2.1 (x.2.1+x.2.2.2.1)+x.2.2.2.2)
        (read x.2.2.1 1+x.2.2.2.2) else read x.2.2.1 b := by
  unfold replace
  rw [refresh_fold]
  apply read_fold_change
  · apply ancestors_nodup
    omega
  · intro a ha
    have h := ancestors_le ha
    omega

end Engine.NaturalMassTree
