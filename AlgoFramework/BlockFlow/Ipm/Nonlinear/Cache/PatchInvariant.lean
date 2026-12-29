import BlockFlow.Ipm.Nonlinear.Cache.Price

/-!
# Invariants during a partially processed block update

During the neighbor loop, some prices have their old matrix and
column terms and some have their new terms. The internal price
identity, norm, and leaf-tree invariant hold for both types. This
allows all writes to be performed sequentially and in place.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open BlockFlow.Rbcd BlockFlow.Impl SaddleSystem

variable {p q : ℕ}

-- Sketch: The price and column embeddings are injective and all
-- three leaf families have disjoint numerical ranges.
@[simp] theorem priceLeaf_eq_iff (j k : Fin p) :
    (priceLeaf (q:=q) j = priceLeaf k) ↔ j=k := by
  simp [priceLeaf, Fin.castAdd_inj]

@[simp] theorem colLeaf_eq_iff (j k : Fin p) :
    (colLeaf (q:=q) j = colLeaf k) ↔ j=k := by
  simp [colLeaf, Fin.natAdd_inj]

@[simp] theorem blockLeaf_eq_iff (i l : Fin q) :
    (blockLeaf (p:=p) i = blockLeaf l) ↔ i=l := by
  simp [blockLeaf, Fin.castAdd_inj, Fin.natAdd_inj]

theorem priceLeaf_ne_colLeaf (j k : Fin p) :
    priceLeaf (q:=q) j ≠ colLeaf k := by
  intro h
  have h' := congrArg Fin.val h
  simp [priceLeaf,colLeaf] at h'
  omega

theorem blockLeaf_ne_priceLeaf (i : Fin q) (j : Fin p) :
    blockLeaf (p:=p) i ≠ priceLeaf j := by
  intro h
  have h' := congrArg Fin.val h
  simp [blockLeaf,priceLeaf] at h'
  omega

theorem blockLeaf_ne_colLeaf (i : Fin q) (j : Fin p) :
    blockLeaf (p:=p) i ≠ colLeaf j := by
  intro h
  have h' := congrArg Fin.val h
  simp [blockLeaf,colLeaf] at h'
  omega

/-- Internal consistency while processing a block. It only refers to
the currently cached price and column terms, which may be partially
updated relative to the newly written primal coordinates. -/
structure LocalRep (S : SaddleSystem) (st : State ℝ S.N S.p S.q) : Prop where
  a_eq : st.a = S.aCoef st.v
  P_eq : ∀ j, st.P j = 200*(st.a j + |S.g j| + st.colB j)
  norm_eq : st.norm = (∑ c, |st.r c|)+∑ j, |st.v j|
  leaves : LeavesRep S st
  tree_inv : STTreeInv (S.p+S.q+S.p) st.tree.weights st.tree.tree

-- Sketch: The invariant at a tick boundary implies internal
-- consistency for the subsequent sparse writes.
theorem State.Rep.localRep {S : SaddleSystem} {st : State ℝ S.N S.p S.q} {r v}
    (h : st.Rep S r v) : LocalRep S st := by
  refine ⟨?_, ?_, ?_, h.leaves, h.tree_inv⟩
  · rw [h.a_eq, h.v_eq]
  · intro j
    rw [h.P_eq, h.a_eq, h.colB_eq]
    rfl
  · rw [h.r_eq, h.v_eq, h.norm_eq]

-- Sketch: Complete the tick invariant once all dynamic column and
-- primal fields have been brought up to date.
theorem LocalRep.finish {S : SaddleSystem} {st : State ℝ S.N S.p S.q} {r v}
    (h : LocalRep S st) (hr : st.r = r) (hv : st.v = v) (hb : st.b = S.bCoef r)
    (hm : st.MTr = S.MT r) (hc : st.colB = Cache.colB S r) (hs : st.scratch = 0) :
    st.Rep S r v := by
  have ha : st.a = S.aCoef v := by rw [h.a_eq,hv]
  have hp : st.P = S.priceRate r v := by
    funext j
    rw [h.P_eq j, ha, hc]
    rfl
  exact ⟨hr,hv,hb,ha,hm,hc,hp,by rw [h.norm_eq,hr,hv],hs,
    leaves_eq h.leaves hp hb ha, h.tree_inv⟩

-- Sketch: The patch computes the new P_j directly from its three
-- current terms, maintains the norm, and updates the price and
-- column leaves without changing any other leaf.
theorem writePriceModel_local {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (hd : d.Rep S) {st : State ℝ S.N S.p S.q} (h : LocalRep S st)
    (j : Fin S.p) (vnew mnew bnew : ℝ) :
    LocalRep S (writePriceModel d st j vnew mnew bnew) := by
  let a := 1+|vnew|
  let P := 200*(a+|d.g j|+bnew)
  let C := 200*a*d.colTotal j
  let out := writePriceModel d st j vnew mnew bnew
  have hr : out.r = st.r := rfl
  have hv : out.v = Function.update st.v j vnew := rfl
  have ha : out.a = Function.update st.a j a := rfl
  have hP : out.P = Function.update st.P j P := rfl
  have hb : out.b = st.b := rfl
  have hc : out.colB = Function.update st.colB j bnew := rfl
  have hweights : out.tree.weights =
      Function.update (Function.update st.tree.weights (priceLeaf j) P) (colLeaf j) C := rfl
  have hnorm : out.norm = st.norm+(a-st.a j) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ha, hv, h.a_eq]
    funext l
    by_cases hl : l=j
    · subst l; simp [a, aCoef]
    · simp [Function.update_of_ne hl, aCoef]
  · intro l
    rw [hP,ha,hc]
    by_cases hl : l=j
    · subst l; simp [P,hd.g]
    · simpa [Function.update_of_ne hl] using h.P_eq l
  · rw [hnorm,h.norm_eq,hr,hv,sum_abs_update,h.a_eq]
    unfold a aCoef
    ring
  · refine ⟨?_,?_,?_⟩
    · intro l
      rw [hweights, hP, Function.update_of_ne (priceLeaf_ne_colLeaf l j)]
      by_cases hl : l=j
      · subst l; simp
      · rw [Function.update_of_ne hl, Function.update_of_ne (fun hh => hl ((priceLeaf_eq_iff l j).mp hh))]
        exact h.leaves.1 l
    · intro i
      rw [hweights, hb, Function.update_of_ne (blockLeaf_ne_colLeaf i j),
        Function.update_of_ne (blockLeaf_ne_priceLeaf i j)]
      exact h.leaves.2.1 i
    · intro l
      rw [hweights,ha]
      by_cases hl : l=j
      · subst l; simp [C,hd.colTotal]
      · rw [Function.update_of_ne hl, Function.update_of_ne (fun hh => hl ((colLeaf_eq_iff l j).mp hh)),
          Function.update_of_ne (Ne.symm (priceLeaf_ne_colLeaf j l))]
        exact h.leaves.2.2 l
  · exact setLeafModel_inv (setLeafModel_inv h.tree_inv _ _) _ _

end BlockFlow.Ipm.Nonlinear.Cache
