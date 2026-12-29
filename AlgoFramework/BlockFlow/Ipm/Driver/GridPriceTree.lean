import BlockFlow.Ipm.Driver.GridTreePatches

/-! The price-only transition preserves primal caches and replaces just
its two sampler leaves. The same integer batch update realizes the
exact next finite-state tree invariant. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow BlockFlow.Impl BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData BlockFlow.Gen.NaturalSampler
open Engine.FixedGrid Engine.FixedGrid.Price Engine.NaturalMassTree
variable {S : SaddleSystem}

def pricePatches (p q : Nat) (out : Updates.ColumnUpdate) : List Engine.NaturalMassTree.Patch :=
  [(out.1,out.2.2.2.1),(p+q+out.1,out.2.2.2.2)]

/-- The actual cached predictor's output updates precisely the two
price-column weights of the finite state. -/
theorem finitePrice_tree_valid (a : ScalarData S) (d : SysData ℝ S.N S.p S.q)
    (R : ℝ) (k g n : Nat) (U s Bmin Bmax : ℝ) (st : FiniteState S) (j : Fin S.p)
    (h N : Nat) (t : List Nat) (hN : N=2^h) (hsize : 2*N ≤ t.length) (hfit : S.p+S.q+S.p ≤ N)
    (hv : Valid t (padded (finiteLeafWeights S d n st.1 st.2)) h 1 0) :
    let next := finiteStep a d R k g n U s Bmin Bmax st (Fin.castAdd S.q j)
    let out := Updates.priceUpdate (j.val,finitePredInput S R k n st.1 st.2 j,finiteColumnTotal S n j)
    let ps := pricePatches S.p S.q out
    Valid (batch (ps,h,N,t)) (padded (finiteLeafWeights S d n next.1 next.2)) h 1 0 := by
  intro next out ps
  let vNew := cachedPredict (finitePredInput S R k n st.1 st.2 j)
  let w := padded (finiteLeafWeights S d n st.1 st.2)
  let w' := padded (finiteLeafWeights S d n next.1 next.2)
  let pNew := rateRaw (n,vNew,truncateReal n (S.g j),(0,0)) (finiteColumnCache S n st.1 j)
  let cNew := columnLeaf n vNew (finiteColumnTotal S n j)
  have he : ps=[(j.val,pNew),(S.p+S.q+j.val,cNew)] := rfl
  have hnext : next=(st.1,Function.update st.2 j vNew) := by unfold next finiteStep; rw [Fin.addCases_left]
  have hr : next.1=st.1 := by rw [hnext]
  have hvNew : next.2 j=vNew := by rw [hnext]; exact Function.update_self j vNew st.2
  have hvOld (l : Fin S.p) (hne : l≠j) : next.2 l=st.2 l := by
    rw [hnext]
    exact Function.update_of_ne hne _ _
  have hf : ∀ p ∈ ps, p.1<N := by
    intro p hp
    rw [he] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> omega
  have hbatch := batch_valid (ps,h,N,t) w hN hsize hv hf
  have hweight : patchWeights w ps=w' := by
    rw [he]
    funext b
    change Function.update (Function.update w j.val pNew) (S.p+S.q+j.val) cNew b=w' b
    by_cases hb : b<S.p+S.q+S.p
    · let l : Fin (S.p+S.q+S.p) := ⟨b,hb⟩
      change Function.update (Function.update w j.val pNew) (S.p+S.q+j.val) cNew l.val = w' l.val
      refine Fin.addCases (motive := fun l =>
        Function.update (Function.update w j.val pNew) (S.p+S.q+j.val) cNew l.val=w' l.val) ?_ ?_ l
      · intro f
        refine Fin.addCases (motive := fun f =>
          Function.update (Function.update w j.val pNew) (S.p+S.q+j.val) cNew (Fin.castAdd S.p f).val=
            w' (Fin.castAdd S.p f).val) ?_ ?_ f
        · intro l'
          have hnc : l'.val≠S.p+S.q+j.val := by omega
          change Function.update (Function.update w j.val pNew) (S.p+S.q+j.val) cNew l'.val=w' l'.val
          rw [Function.update_of_ne hnc]
          have hlt : l'.val<S.p+S.q+S.p := by omega
          have eh : (⟨l'.val,hlt⟩ : Fin (S.p+S.q+S.p))=Fin.castAdd S.p (Fin.castAdd S.q l') := Fin.ext rfl
          unfold w' padded
          rw [dif_pos hlt,eh]
          simp only [finiteLeafWeights,Fin.addCases_left,hr]
          by_cases e : l'=j
          · subst l'; rw [Function.update_self]
            unfold finitePriceHeader
            rw [hvNew]
          · have he' : l'.val≠j.val := fun hh => e (Fin.ext hh)
            rw [Function.update_of_ne he']
            unfold w padded
            rw [dif_pos hlt,eh]
            simp only [finiteLeafWeights,Fin.addCases_left]
            unfold finitePriceHeader
            rw [hvOld l' e]
        · intro i
          have hp : S.p+i.val≠j.val := by omega
          have hc : S.p+i.val≠S.p+S.q+j.val := by omega
          change Function.update (Function.update w j.val pNew) (S.p+S.q+j.val) cNew (S.p+i.val)=w' (S.p+i.val)
          rw [Function.update_of_ne hc,Function.update_of_ne hp]
          have hlt : S.p+i.val<S.p+S.q+S.p := by omega
          have eh : (⟨S.p+i.val,hlt⟩ : Fin (S.p+S.q+S.p))=Fin.castAdd S.p (Fin.natAdd S.p i) := Fin.ext rfl
          unfold w w' padded
          rw [dif_pos hlt,dif_pos hlt,eh]
          simp only [finiteLeafWeights,Fin.addCases_left,Fin.addCases_right,hr]
      · intro l'
        have hp : S.p+S.q+l'.val≠j.val := by omega
        change Function.update (Function.update w j.val pNew) (S.p+S.q+j.val) cNew
          (S.p+S.q+l'.val)=w' (S.p+S.q+l'.val)
        have hlt : S.p+S.q+l'.val<S.p+S.q+S.p := by omega
        have eh : (⟨S.p+S.q+l'.val,hlt⟩ : Fin (S.p+S.q+S.p))=Fin.natAdd (S.p+S.q) l' := Fin.ext rfl
        unfold w' padded
        rw [dif_pos hlt,eh]
        simp only [finiteLeafWeights,Fin.addCases_right]
        by_cases e : l'=j
        · subst l'; rw [Function.update_self,hvNew]
        · have hc : S.p+S.q+l'.val≠S.p+S.q+j.val := fun hh => e (Fin.ext (by omega))
          rw [Function.update_of_ne hc,Function.update_of_ne hp]
          unfold w padded
          rw [dif_pos hlt,eh]
          simp only [finiteLeafWeights,Fin.addCases_right,hvOld l' e]
    · have hp : b≠j.val := by omega
      have hc : b≠S.p+S.q+j.val := by omega
      rw [Function.update_of_ne hc,Function.update_of_ne hp]
      simp [w,w',padded,hb]
  change Valid (batch (ps,h,N,t)) (patchWeights w ps) h 1 0 at hbatch
  rwa [hweight] at hbatch

end BlockFlow.Ipm.Driver
