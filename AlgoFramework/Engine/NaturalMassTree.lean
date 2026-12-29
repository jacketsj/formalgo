import Engine.Iterate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! A complete natural-weight sum tree in flat heap order (root at
index one). Range traversal reads exactly one left-child total at each
level. Tickets use the half-open-on-the-left convention `(prefix,prefix
+ weight]`, so zero-weight leaves can never be chosen. -/

namespace Engine.NaturalMassTree
open Finset

def read (t : List Nat) (i : Nat) : Nat := t.getD i 0

/-- The abstract weight of a consecutive interval of leaves. -/
def mass (w : Nat → Nat) (start len : Nat) : Nat := ∑ j ∈ range len, w (start+j)

@[simp] theorem mass_zero (w : Nat → Nat) (s : Nat) : mass w s 0 = 0 := by simp [mass]
@[simp] theorem mass_one (w : Nat → Nat) (s : Nat) : mass w s 1 = w s := by simp [mass]

theorem mass_add (w : Nat → Nat) (s n m : Nat) :
    mass w s (n+m) = mass w s n + mass w (s+n) m := by
  unfold mass
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  omega

/-- All cached totals and leaf weights in a complete subtree. Subtrees
are represented by heap addresses and their leftmost leaf index. -/
def Valid (t : List Nat) (w : Nat → Nat) : Nat → Nat → Nat → Prop
  | 0, a, s => read t a = w s
  | h+1, a, s => read t a = read t (2*a)+read t (2*a+1) ∧
    Valid t w h (2*a) s ∧ Valid t w h (2*a+1) (s+2^h)

theorem total_eq_mass {t : List Nat} {w : Nat → Nat} {h a s : Nat}
    (hv : Valid t w h a s) : read t a = mass w s (2^h) := by
  induction h generalizing a s with
  | zero => simpa [Valid] using hv
  | succ h ih =>
    rcases hv with ⟨ht,hl,hr⟩
    rw [ht,ih hl,ih hr,pow_succ,show 2^h*2 = 2^h+2^h by omega,mass_add]

/-- A node address and remaining positive ticket. -/
abbrev Cursor := Nat × Nat

def move (t : List Nat) (p : Cursor) : Cursor :=
  let left := min (2*p.1) t.length
  if p.2 ≤ read t left then (left,p.2)
  else (min (2*p.1+1) t.length,p.2-read t left)

def descend (t : List Nat) (h : Nat) (p : Cursor) : Cursor := (move t)^[h] p

/-- The integer descent chooses precisely a positive-mass interval. -/
theorem descend_interval {t : List Nat} {w : Nat → Nat} {h a s u : Nat}
    (hv : Valid t w h a s) (hfit : (a+1)*2^h ≤ t.length) (hu : 0 < u) (ht : u ≤ read t a) :
    ∃ j, j < 2^h ∧ (descend t h (a,u)).1 = a*2^h+j ∧
      mass w s j < u ∧ u ≤ mass w s (j+1) := by
  induction h generalizing a s u with
  | zero =>
    refine ⟨0,by simp,by simp [descend],by simpa using hu,?_⟩
    simpa [Valid,mass] using hv ▸ ht
  | succ h ih =>
    rcases hv with ⟨hroot,hl,hr⟩
    have hfR : (2*a+1+1)*2^h ≤ t.length := by
      convert hfit using 1
      rw [pow_succ]; ring
    have hfL : (2*a+1)*2^h ≤ t.length := (Nat.mul_le_mul_right _ (by omega)).trans hfR
    have hlcap : 2*a ≤ t.length := (show 2*a ≤ (2*a+1)*2^h from
      (by omega : 2*a ≤ 2*a+1).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos h))).trans hfL
    have hrcap : 2*a+1 ≤ t.length := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos h)).trans hfL
    by_cases hleft : u ≤ read t (2*a)
    · obtain ⟨j,hj,ha,hlo,hhi⟩ := ih hl hfL hu hleft
      refine ⟨j,by rw [pow_succ]; omega,?_,hlo,hhi⟩
      unfold descend at ha ⊢
      rw [Function.iterate_succ_apply,show move t (a,u) = (2*a,u) by simp [move,hleft,min_eq_left hlcap,min_eq_left hrcap],ha,pow_succ]
      ring
    · have hu' : 0 < u-read t (2*a) := Nat.sub_pos_of_lt (lt_of_not_ge hleft)
      have ht' : u-read t (2*a) ≤ read t (2*a+1) := by rw [hroot] at ht; omega
      obtain ⟨j,hj,ha,hlo,hhi⟩ := ih hr hfR hu' ht'
      refine ⟨2^h+j,by rw [pow_succ]; omega,?_,?_,?_⟩
      · unfold descend at ha ⊢
        rw [Function.iterate_succ_apply,show move t (a,u) = (2*a+1,u-read t (2*a)) by
          simp [move,hleft,min_eq_left hlcap,min_eq_left hrcap],ha,pow_succ]
        ring
      · rw [mass_add,← total_eq_mass hl]
        omega
      · rw [show 2^h+j+1 = 2^h+(j+1) by omega,mass_add,← total_eq_mass hl]
        omega

/-- Integer ticket for the specified uniform draw. For positive cap
and draw-alphabet size, this is the upward-rounded exact draw value. -/
def ticket (B D x : Nat) : Nat := ((x+1)*B-1)/D+1

theorem ticket_le_iff {B D x u : Nat} (hB : 0 < B) (hD : 0 < D) :
    ticket B D x ≤ u ↔ (x+1)*B ≤ D*u := by
  have hp : 0 < (x+1)*B := Nat.mul_pos (by omega) hB
  unfold ticket
  rw [← Nat.lt_iff_add_one_le,Nat.div_lt_iff_lt_mul hD,Nat.mul_comm u D]
  omega

/-- Height, number of padded leaves, flat tree, draw cap, alphabet size,
and draw. The sentinel `N` denotes idle. -/
abbrev Input := Nat × Nat × List Nat × Nat × Nat × Nat

def select (x : Input) : Nat :=
  let u := ticket x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  if u ≤ read x.2.2.1 1 then (descend x.2.2.1 x.1 (1,u)).1-x.2.1 else x.2.1

/-- The result is either the idle sentinel or the unique leaf selected
by the original integral prefix boundaries. -/
theorem select_spec (x : Input) (w : Nat → Nat) (hN : x.2.1 = 2^x.1)
    (hv : Valid x.2.2.1 w x.1 1 0) (hsize : 2*x.2.1 ≤ x.2.2.1.length) :
    let u := ticket x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
    (select x = x.2.1 ∧ mass w 0 x.2.1 < u) ∨
    (select x < x.2.1 ∧ mass w 0 (select x) < u ∧ u ≤ mass w 0 (select x+1)) := by
  intro u
  have htotal : read x.2.2.1 1 = mass w 0 x.2.1 := by rw [hN,← total_eq_mass hv]
  have hu : 0 < u := Nat.succ_pos _
  by_cases h : u ≤ read x.2.2.1 1
  · have heq : select x = (descend x.2.2.1 x.1 (1,u)).1-x.2.1 := by
      unfold select
      change (if u ≤ read x.2.2.1 1 then _ else _) = _
      rw [if_pos h]
    obtain ⟨j,hj,ha,hlo,hhi⟩ := descend_interval hv (by simpa [hN] using hsize) hu h
    have he : select x = j := by rw [heq,ha,hN]; omega
    right
    rw [he,hN]
    exact ⟨hj,hlo,hhi⟩
  · have heq : select x = x.2.1 := by
      unfold select
      change (if u ≤ read x.2.2.1 1 then _ else _) = _
      rw [if_neg h]
    left
    exact ⟨heq,by rw [← htotal]; omega⟩

end Engine.NaturalMassTree
