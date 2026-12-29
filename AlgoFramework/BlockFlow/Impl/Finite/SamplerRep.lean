import Engine.FixedGridSampler
import BlockFlow.Rbcd.Scalar.GridSampler.Selector
import BlockFlow.Ipm.Driver.GridAttempt
import BlockFlow.Impl.Finite.StorageRep

/-!
# Shared sampler representation

The mutable top tree represents the exact rounded leaf numerators of
the current finite state. A compact static column is a segment of the
shared forest, with its ordered block-key interval. The segment is
used only in the representation proof of the offset query.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Rbcd.SaddleSystem
open Engine.FixedGrid Engine.FixedGrid.Storage
open Engine.NaturalMassTree BlockFlow.Gen.NaturalSampler

variable {S : SaddleSystem}

/-- Representation of the immutable heap forest and block identifiers.
Each descriptor retains the corresponding original compact-column
order and the exact rounded-column total at its root. -/
structure SamplerTablesRep (d : SysData ℝ S.N S.p S.q) (n H : Nat)
    (t : SamplerTables) : Prop where
  length : t.1.length = S.p
  count : ∀ j : Fin S.p, (columnSpan t j.val).2.1 = d.colLen j
  power : ∀ j : Fin S.p, (columnSpan t j.val).2.2.2.2 = 2^(columnSpan t j.val).2.2.2.1
  height : ∀ j : Fin S.p, (columnSpan t j.val).2.2.2.1 ≤ H
  supportFit : ∀ j : Fin S.p, d.colLen j ≤ (columnSpan t j.val).2.2.2.2
  keysFit : ∀ j : Fin S.p, (columnSpan t j.val).1 + d.colLen j ≤ t.2.1.length
  heapFit : ∀ j : Fin S.p,
    (columnSpan t j.val).2.2.1+2*(columnSpan t j.val).2.2.2.2 ≤ t.2.2.length
  key : ∀ (j : Fin S.p) (l : Fin (d.colLen j)),
    Storage.read t.2.1 ((columnSpan t j.val).1+l.val) = (d.colBlk j l).val
  root : ∀ j : Fin S.p, Forest.readAt
    (t.2.2,(columnSpan t j.val).2.2.1,2*(columnSpan t j.val).2.2.2.2) 1 =
      finiteColumnTotal S n j
  valid : ∀ j : Fin S.p, Valid (Forest.slice
    (t.2.2,(columnSpan t j.val).2.2.1,2*(columnSpan t j.val).2.2.2.2))
      (padded (finiteColumnWeights S d n j)) (columnSpan t j.val).2.2.2.1 1 0

structure TopTreeRep (d : SysData ℝ S.N S.p S.q) (n : Nat) (t : TopTree)
    (st : FiniteState S) : Prop where
  power : t.2.1 = 2^t.1
  fit : S.p+S.q+S.p ≤ t.2.1
  size : 2*t.2.1 ≤ t.2.2.length
  valid : Valid t.2.2 (padded (finiteLeafWeights S d n st.1 st.2)) t.1 1 0

/-- Encode a mathematical option using the idle sentinel at the end
of the option array. -/
def optionCode {n : Nat} (x : Option (Fin n)) : Nat :=
  match x with
  | none => n
  | some i => i.val

/-- Public cap is outward rounded on the squared grid. -/
noncomputable def samplerParameters (n : Nat) (U s : ℝ) (D H : Nat) : SamplerParams :=
  (ceilReal (n*n) (rate U s),D,H)

theorem samplerParameters_cap (n : Nat) (U s : ℝ) (D H : Nat) :
    ((samplerParameters n U s D H).1 : ℝ)/(n : ℝ)^2 = gridRateCap n U s := by
  simp [samplerParameters,gridRateCap,pow_two]

/-- The compact column query realizes the exact second-level rule.
An entirely zero-rounded column returns the idle code. -/
theorem columnPick_eq {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S) {n H D : Nat}
    [NeZero D] (hn : 0 < n) {t : SamplerTables} (ht : SamplerTablesRep d n H t)
    (j : Fin S.p) (x : Fin D) :
    columnPick ((S.p,S.q),t,j.val,D,x.val,H) =
      optionCode (if 0 < (SamplingMagnitudes.ofGrid S n hn).system.colTotal j then
        (Gen.Selection.select D ((SamplingMagnitudes.ofGrid S n hn).system.colTotal j)
          (fun i => (SamplingMagnitudes.ofGrid S n hn).system.mBlock i j) x).map
          (Fin.natAdd S.p)
        else none) := by
  let sp := columnSpan t j.val
  let seg : Forest.Segment := (t.2.2,sp.2.2.1,2*sp.2.2.2.2)
  let μ := finiteColumnTotal S n j
  let f := Forest.selectAt (sp.2.2.2.1,sp.2.2.2.2,seg,μ,D,x.val)
  have hquery : Forest.selectAt (columnForestInput
      (columnFrame ((S.p,S.q),t,j.val,D,x.val,H)))=f := by
    change Forest.selectAt (min sp.2.2.2.1 H,sp.2.2.2.2,seg,Forest.readAt seg 1,D,x.val)=_
    rw [min_eq_left (ht.height j),ht.root j]
  have hf : f = select (sp.2.2.2.1,sp.2.2.2.2,Forest.slice seg,μ,D,x.val) :=
    Forest.selectAt_eq _
  have htotal : (μ : ℝ)/(n : ℝ) = (SamplingMagnitudes.ofGrid S n hn).system.colTotal j :=
    finiteColumn_total hd hn j
  have hnr : (0 : ℝ)<n := by exact_mod_cast hn
  unfold columnPick
  dsimp only
  rw [hquery]
  change columnFinish ((S.p,S.q),t.2.1,sp) f = _
  by_cases hμ : 0<μ
  · have hpos : 0 < (SamplingMagnitudes.ofGrid S n hn).system.colTotal j := by
      rw [← htotal]
      exact div_pos (by exact_mod_cast hμ) hnr
    rw [if_pos hpos]
    have hpick := finiteColumnPick_eq hd hn j hμ (Forest.slice seg) (ht.power j)
      (by simp [seg,sp]) (ht.supportFit j) (ht.valid j) x
    unfold treePick at hpick
    rw [← hf] at hpick
    by_cases hlt : f<d.colLen j
    · rw [dif_pos hlt] at hpick
      rw [← hpick]
      have hk : f<sp.2.2.2.2 := hlt.trans_le (ht.supportFit j)
      have hkey := ht.key j ⟨f,hlt⟩
      unfold columnFinish optionCode
      dsimp only
      rw [ht.count j,if_pos ⟨hlt,hk⟩,hkey,if_pos (d.colBlk j ⟨f,hlt⟩).isLt]
      rfl
    · rw [dif_neg hlt] at hpick
      rw [← hpick]
      unfold columnFinish
      dsimp only
      rw [ht.count j,if_neg (fun h => hlt h.1)]
      rfl
  · have hz : μ=0 := by omega
    have hzero : (SamplingMagnitudes.ofGrid S n hn).system.colTotal j=0 := by
      rw [← htotal,hz]
      simp
    rw [hzero,if_neg (lt_irrefl _)]
    have hsentinel : f=sp.2.2.2.2 := by
      unfold f Forest.selectAt
      rw [hz,show Forest.readAt seg 1=μ from ht.root j,hz]
      simp [ticket]
    unfold columnFinish
    dsimp only
    rw [hsentinel,if_neg (fun h => (lt_irrefl _) h.2)]
    rfl

/-- The whole stored two-level selector agrees with the finite process
on every draw pair. No approximation of the integer tickets occurs. -/
theorem sample_eq {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S) {n H D : Nat}
    [NeZero D] (hn : 0 < n) {tables : SamplerTables} (ht : SamplerTablesRep d n H tables)
    {top : TopTree} {st : FiniteState S} (hTop : TopTreeRep d n top st)
    (U s : ℝ) (hcap : 0 < (samplerParameters n U s D H).1)
    (x : Fin D × Fin D) :
    sample ((S.p,S.q),tables,top,samplerParameters n U s D H,(x.1.val,x.2.val)) =
      optionCode ((SamplingMagnitudes.ofGrid S n hn).system.sel2 (gridRateCap n U s) D
        (decoded n st).1 (decoded n st).2 x) := by
  let mag := SamplingMagnitudes.ofGrid S n hn
  let B := (samplerParameters n U s D H).1
  let z := select (top.1,top.2.1,top.2.2,B,D,x.1.val)
  have hfirst := finiteTopPick_eq hd hn hcap top.2.2 hTop.power hTop.size hTop.fit
    st.1 st.2 hTop.valid x.1
  rw [samplerParameters_cap] at hfirst
  change (if h : z<S.p+S.q+S.p then some ⟨z,h⟩ else none) =
    Gen.Selection.select D (gridRateCap n U s) (mag.system.leafWeight
      (decoded n st).1 (decoded n st).2) x.1 at hfirst
  unfold sample
  change finishPick (z,((S.p,S.q),tables,samplerParameters n U s D H,x.2.val)) = _
  unfold SaddleSystem.sel2
  rw [← hfirst]
  by_cases hz : z<S.p+S.q+S.p
  · rw [dif_pos hz]
    let l : Fin (S.p+S.q+S.p) := ⟨z,hz⟩
    change finishPick (l.val,((S.p,S.q),tables,samplerParameters n U s D H,x.2.val)) = _
    refine Fin.addCases (motive := fun l =>
      finishPick (l.val,((S.p,S.q),tables,samplerParameters n U s D H,x.2.val)) =
        optionCode (Fin.addCases
          (Fin.addCases (fun j => some (Fin.castAdd S.q j)) (fun i => some (Fin.natAdd S.p i)))
          (fun j => if 0 < mag.system.colTotal j then
              (Gen.Selection.select D (mag.system.colTotal j)
                (fun i => mag.system.mBlock i j) x.2).map (Fin.natAdd S.p)
            else none) l)) ?_ ?_ l
    · intro i
      simp only [Fin.addCases_left,Fin.val_castAdd,finishPick,optionCount]
      rw [if_pos i.isLt]
      refine Fin.addCases (motive := fun i : Fin (S.p+S.q) =>
        i.val = optionCode (Fin.addCases (fun j => some (Fin.castAdd S.q j))
          (fun k => some (Fin.natAdd S.p k)) i)) ?_ ?_ i
      · intro j
        simp [optionCode]
      · intro k
        simp [optionCode]
    · intro j
      simp only [Fin.addCases_right,Fin.val_natAdd,finishPick,optionCount]
      rw [if_neg (by omega : ¬ S.p+S.q+j.val < S.p+S.q),if_pos (by omega)]
      have hr : secondRequest (S.p+S.q+j.val,((S.p,S.q),tables,
          samplerParameters n U s D H,x.2.val)) = ((S.p,S.q),tables,j.val,D,x.2.val,H) := by
        simp [secondRequest,optionCount,samplerParameters]
      rw [hr]
      exact columnPick_eq hd hn ht j x.2
  · rw [dif_neg hz]
    unfold finishPick optionCount optionCode
    dsimp only
    rw [if_neg (by omega),if_neg hz]

end BlockFlow.Impl.Finite
