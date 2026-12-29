import BlockFlow.Impl.CMGSelector.ThresholdCursorExact
import BlockFlow.Impl.CMGSelector.ThresholdWordExact

/-! # Exact physical cut assembly

The mass sum selects the same threshold branch as the source.
Reversed cursor writes reproduce the exact ordered lists of
the original cons traversal. The proof keeps classification
and vertex order aligned at every read.
-/

namespace BlockFlow.Impl.CMGSelector.ThresholdAssemble

open Engine Engine.Library Engine.RationalWords
open ThresholdWords (oriented near far classify values)

variable {n : Nat}

def massTerm (d p : Fin n → ℚ) (μ r : ℚ) (reflect : Bool) (v : Fin n) : ℚ :=
  if near r (oriented (p v-μ) reflect) then d v else 0

def nearMass (d p : Fin n → ℚ) (μ r : ℚ) (reflect : Bool) (active : List (Fin n)) : ℚ :=
  (active.map (massTerm d p μ r reflect)).sum

def source (C : Nat) (d p : Fin n → ℚ) (μ r t halfS : ℚ) (reflect : Bool) (active : List (Fin n)) : Input :=
  (C,active.length,active.map Fin.val,values d p μ r t reflect active,encode halfS)

-- Sketch: The physical mass column is the weight exactly
-- at a near vertex. Both the source contributions and their
-- ordered prefix sums fit the common guard cap.
theorem sum_exact (C : Nat) (d p : Fin n → ℚ) (μ r t halfS : ℚ) (reflect : Bool) (active : List (Fin n))
    (hd : ∀ v ∈ active, Guard.within C (encode (d v)))
    (hprefix : ∀ i ≤ active.length, Guard.within C (encode (nearMass d p μ r reflect (active.take i)))) :
    summed (source C d p μ r t halfS reflect active) =
      (source C d p μ r t halfS reflect active,1,encode (nearMass d p μ r reflect active)) := by
  let x := source C d p μ r t halfS reflect active
  let f (i : Nat) := encode (nearMass d p μ r reflect (active.take i))
  have hterm (i : Nat) (hi : i < active.length) : (term x.2 i).2 = encode (massTerm d p μ r reflect active[i]) := by
    change (Coordinates.read (values d p μ r t reflect active) i).2.2.2.2 = _
    simp [Coordinates.read,values,classify,massTerm,hi]
  have hnext (i : Nat) (hi : i < active.length) :
      f (i+1) = encode (nearMass d p μ r reflect (active.take i)+massTerm d p μ r reflect active[i]) := by
    unfold f nearMass
    rw [List.take_succ_eq_append_getElem hi,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
  have h := IndexFold.output_exact size term (sumInput x) f rfl hprefix
    (by
      intro i hi
      change i < active.length at hi
      change Guard.within C (term x.2 i).2
      rw [hterm i hi]
      unfold massTerm
      split
      · exact hd _ (List.getElem_mem hi)
      · exact Guard.zero_within C)
    (by
      intro i hi
      change i < active.length at hi
      change Service.reply (1,f i,(term x.2 i).2) = Service.scalar (f (i+1))
      rw [hterm i hi,hnext i hi]
      change Service.scalar (add (f i,encode (massTerm d p μ r reflect active[i]))) = _
      unfold f
      rw [add_encode])
  change IndexFold.output size term (sumInput x) = (1,f active.length) at h
  unfold summed
  rw [h]
  simp only [f,List.take_length]

-- Sketch: One indexed read of the physical classification
-- table pairs each reversed original vertex with exactly
-- its own classification record.
theorem reverse_rows (C : Nat) (d p : Fin n → ℚ) (μ r t halfS : ℚ) (reflect : Bool) (active : List (Fin n))
    (b flag : Nat) (s : Words) :
    let z : Env := ((source C d p μ r t halfS reflect active,flag,s),b)
    (List.range (count z)).map (fun i => (vertex z i,read z i)) =
      active.reverse.map (fun v => (v.val,classify (d v) r t (oriented (p v-μ) reflect))) := by
  dsimp only
  apply List.ext_getElem
  · simp [count,source]
  · intro i hi hj
    have h : i < active.length := by simpa [count,source] using hj
    have hrev : i < active.reverse.length := by simpa using h
    have hj' : active.length-1-i < active.length := by omega
    simp only [List.getElem_map,List.getElem_range,List.getElem_reverse]
    have he : active.length - (i+1) = active.length-1-i := by omega
    simp [vertex,read,count,source,Coordinates.read,values,hj',he]

-- Sketch: With the chosen mass comparison fixed, a physical
-- cursor selects the appropriate row flag. Reverse traversal
-- and mapping of the paired rows give the literal source lists.
theorem chosen_cursors (C : Nat) (d p : Fin n → ℚ) (μ r t halfS : ℚ) (reflect : Bool) (active : List (Fin n))
    (flag : Nat) (s : Words) (b : Bool) :
    let z : Env := ((source C d p μ r t halfS reflect active,flag,s),if b then 1 else 0)
    let q (v : Fin n) := oriented (p v-μ) reflect
    (assembled z).2.2.1 = Radix.padded active.length
      (((active.filter fun v => decide (if b then far t (q v) else 0 < q v)).reverse).map Fin.val) ∧
    (assembled z).2.2.2 = Radix.padded active.length
      (((active.filter fun v => decide (if b then near r (q v) else q v ≤ 0)).reverse).map Fin.val) := by
  dsimp only
  let z : Env := ((source C d p μ r t halfS reflect active,flag,s),if b then 1 else 0)
  have h := cursors_exact z
  have hrows := reverse_rows C d p μ r t halfS reflect active (if b then 1 else 0) flag s
  change (List.range (count z)).map (fun i => (vertex z i,read z i)) = _ at hrows
  let hleft (rr : Nat × ThresholdWords.Row) : Bool := decide (left z rr.2)
  let hright (rr : Nat × ThresholdWords.Row) : Bool := decide (right z rr.2)
  have hl : (((List.range (count z)).filter fun i => decide (left z (read z i))).map (vertex z)) =
      ((active.reverse.map (fun v => (v.val,classify (d v) r t (oriented (p v-μ) reflect)))).filter hleft).map Prod.fst := by
    rw [← hrows,List.filter_map,List.map_map]
    rfl
  have hr : (((List.range (count z)).filter fun i => decide (right z (read z i))).map (vertex z)) =
      ((active.reverse.map (fun v => (v.val,classify (d v) r t (oriented (p v-μ) reflect)))).filter hright).map Prod.fst := by
    rw [← hrows,List.filter_map,List.map_map]
    rfl
  rw [hl,hr] at h
  change (assembled z).2.2.1 = _ ∧ (assembled z).2.2.2 = _
  have hL (v : Fin n) : hleft (v.val,classify (d v) r t (oriented (p v-μ) reflect)) =
      decide (if b then far t (oriented (p v-μ) reflect) else 0 < oriented (p v-μ) reflect) := by
    cases b <;> simp [hleft,left,z,classify]
  have hR (v : Fin n) : hright (v.val,classify (d v) r t (oriented (p v-μ) reflect)) =
      decide (if b then near r (oriented (p v-μ) reflect) else oriented (p v-μ) reflect ≤ 0) := by
    cases b <;> simp [hright,right,z,classify,not_lt]
  simp only [List.filter_map,List.map_map,Function.comp_def,hL,hR,List.filter_reverse] at h
  exact h

-- Sketch: Compute the near mass and compare it to half
-- the total mass using exact word comparisons. The selected
-- cursor prefixes are precisely those of the stated branch.
theorem output_exact (C : Nat) (d p : Fin n → ℚ) (μ r t halfS : ℚ) (reflect : Bool) (active : List (Fin n))
    (hd : ∀ v ∈ active, Guard.within C (encode (d v)))
    (hprefix : ∀ i ≤ active.length, Guard.within C (encode (nearMass d p μ r reflect (active.take i)))) :
    let b := decide (halfS ≤ nearMass d p μ r reflect active)
    let q (v : Fin n) := oriented (p v-μ) reflect
    (output (source C d p μ r t halfS reflect active)).2 =
      (1,Radix.padded active.length (((active.filter fun v => decide (if b then far t (q v) else 0 < q v)).reverse).map Fin.val),
        Radix.padded active.length (((active.filter fun v => decide (if b then near r (q v) else q v ≤ 0)).reverse).map Fin.val)) := by
  let x := source C d p μ r t halfS reflect active
  let b := decide (halfS ≤ nearMass d p μ r reflect active)
  let s := encode (nearMass d p μ r reflect active)
  have hsum := sum_exact C d p μ r t halfS reflect active hd hprefix
  have henv : env (summed x) = ((x,1,s),if b then 1 else 0) := by
    rw [hsum]
    unfold env
    change ((x,1,s),if ThresholdWords.wordLe (encode halfS) s then 1 else 0) = _
    by_cases h : halfS ≤ nearMass d p μ r reflect active
    · have hw := (ThresholdWords.wordLe_exact halfS (nearMass d p μ r reflect active)).mpr h
      simp [b,s,h,hw]
    · have hw : ¬ ThresholdWords.wordLe (encode halfS) (encode (nearMass d p μ r reflect active)) :=
        fun he => h ((ThresholdWords.wordLe_exact _ _).mp he)
      simp [b,s,h,hw]
  change (assembled (env (summed x))).2 = _
  rw [henv]
  let z : Env := ((x,1,s),if b then 1 else 0)
  have hflag : (assembled z).2.1 = 1 := flag_exact z rfl (by
    intro i hi
    have hi' : i < active.length := hi
    have hj : active.length-1-i < active.length := by omega
    simp [read,count,z,x,source,Coordinates.read,values,classify,hj])
  have h := chosen_cursors C d p μ r t halfS reflect active 1 s b
  exact Prod.ext hflag (Prod.ext h.1 h.2)

end BlockFlow.Impl.CMGSelector.ThresholdAssemble
