import BlockFlow.Impl.BuildWords.BuilderCoefficientLower
import MachineKit.RowChanges

/-! Each coefficient row contains only existing bounded frame words
and literal zero/one fields. The mutable output table keeps its
allocation and every written cell stays within the same fixed cap.
An explicit invariant avoids inferring growth from a wide conditional
tuple action. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control Formalgo

-- The loop carries a wide source frame and one mutable row table.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem vertex_size {M : Nat} (hm : 1<M) {x : Input} (hx : SizeOK M x) (i : Nat) :
    SizeOK M (vertex x i) := by
  have h := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hx).2).2).2
  have hg := (SizeOK.pair_iff.mp h).1
  have hd : SizeOK M (default : Vertex) := by
    change SizeOK M ((((0,0),0),((0,0),0)) : Vertex)
    simp only [SizeOK.pair_iff,SizeOK.nat_iff]
    omega
  exact SizeOK.rowGet hg hd

private theorem edge_size {M : Nat} (hm : 1<M) {x : Input} (hx : SizeOK M x) (i : Nat) :
    SizeOK M (edge x i) := by
  have h := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hx).2).2).2
  have he := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h).2).1
  have hd : SizeOK M (default : Edge) := by
    change SizeOK M ((0,0,0,((0,0),0),((0,0),0),((0,0),0),((0,0),0),
      ((0,0),0),((0,0),0),((0,0),0)) : Edge)
    simp only [SizeOK.pair_iff,SizeOK.nat_iff]
    omega
  exact SizeOK.rowGet he hd

private theorem group_size {M : Nat} (hm : 1<M) {x : Input} (hx : SizeOK M x) (i : Nat) :
    SizeOK M (group x i) := by
  have h := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hx).2).2).2
  have hg := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h).2).2
  have hd : SizeOK M (default : Group) := by
    change SizeOK M ((0,0,((0,0),0),((0,0),0),((0,0),0),((0,0),0)) : Group)
    simp only [SizeOK.pair_iff,SizeOK.nat_iff]
    omega
  exact SizeOK.rowGet hg hd

private theorem flowFields_size {M : Nat} (hm : 1<M) {x : Input} (hx : SizeOK M x) (i : Nat) :
    SizeOK M (flowFields x i) := by
  obtain ⟨_,he⟩ := SizeOK.pair_iff.mp (edge_size hm hx i)
  obtain ⟨_,he⟩ := SizeOK.pair_iff.mp he
  obtain ⟨_,he⟩ := SizeOK.pair_iff.mp he
  obtain ⟨hf,he⟩ := SizeOK.pair_iff.mp he
  obtain ⟨_,he⟩ := SizeOK.pair_iff.mp he
  obtain ⟨_,he⟩ := SizeOK.pair_iff.mp he
  obtain ⟨hc,he⟩ := SizeOK.pair_iff.mp he
  obtain ⟨hcost,he⟩ := SizeOK.pair_iff.mp he
  obtain ⟨_,hcap⟩ := SizeOK.pair_iff.mp he
  have hh := (SizeOK.pair_iff.mp (vertex_size hm hx (head (edge x i)))).2
  have ht := (SizeOK.pair_iff.mp (vertex_size hm hx (tail (edge x i)))).2
  have hg := (SizeOK.pair_iff.mp
    (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp
      (group_size hm hx (groupOf (edge x i)))).2).2).2).1
  simp only [flowFields,flow,yCap,coeff,cFlow,yLoad,oneWord,SizeOK.pair_iff,SizeOK.nat_iff]
  have h₀ : 0 < M := by omega
  exact ⟨hf,hh,ht,hcap,hc,hg,hcost,⟨hm,h₀⟩,hm⟩

private theorem slackFields_size {M : Nat} (hm : 1<M) {x : Input} (hx : SizeOK M x) (i : Nat) :
    SizeOK M (slackFields x i) := by
  obtain ⟨_,he⟩ := SizeOK.pair_iff.mp (edge_size hm hx i)
  obtain ⟨_,he⟩ := SizeOK.pair_iff.mp he
  obtain ⟨_,he⟩ := SizeOK.pair_iff.mp he
  obtain ⟨_,he⟩ := SizeOK.pair_iff.mp he
  obtain ⟨hs,he⟩ := SizeOK.pair_iff.mp he
  obtain ⟨_,he⟩ := SizeOK.pair_iff.mp he
  obtain ⟨_,he⟩ := SizeOK.pair_iff.mp he
  obtain ⟨_,he⟩ := SizeOK.pair_iff.mp he
  obtain ⟨hc,hcap⟩ := SizeOK.pair_iff.mp he
  unfold slackFields slack yCap cSlack oneWord zero
  simp only [SizeOK.pair_iff,SizeOK.nat_iff]
  have h₀ : 0 < M := by omega
  have hz := And.intro (And.intro h₀ h₀) hm
  exact ⟨hs,hcap,hz,hz,hz,hz,hc,⟨hm,h₀⟩,hm⟩

private theorem loadFields_size {M : Nat} (hm : 1<M) {x : Input} (hx : SizeOK M x) (i : Nat) :
    SizeOK M (loadFields x i) := by
  obtain ⟨_,hg⟩ := SizeOK.pair_iff.mp (group_size hm hx i)
  obtain ⟨hn,hg⟩ := SizeOK.pair_iff.mp hg
  obtain ⟨hl,hg⟩ := SizeOK.pair_iff.mp hg
  obtain ⟨hy,hg⟩ := SizeOK.pair_iff.mp hg
  obtain ⟨hw,hc⟩ := SizeOK.pair_iff.mp hg
  have hs := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hx).2).1
  have ht := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hs).2).2).2
  unfold loadFields load yLoad tau w cLoad natWord groupSize zero
  simp only [SizeOK.pair_iff,SizeOK.nat_iff]
  have h₀ : 0 < M := by omega
  have hz := And.intro (And.intro h₀ h₀) hm
  exact ⟨hl,hy,hz,hz,ht,hw,hc,⟨SizeOK.nat_iff.mp hn,h₀⟩,hm⟩

private theorem flowWrite_size {M : Nat} (hm : 1<M) {s : CoefCursor} (hs : SizeOK M s.1) :
    SizeOK M (flowWrite s).1 := by
  obtain ⟨ha,hb⟩ := SizeOK.pair_iff.mp hs
  exact SizeOK.pair_iff.mpr ⟨ha,SizeOK.rowSet hb (flowFields_size hm (SizeOK.pair_iff.mp ha).1 _)⟩

private theorem slackWrite_size {M : Nat} (hm : 1<M) {s : CoefCursor} (hs : SizeOK M s.1) :
    SizeOK M (slackWrite s).1 := by
  obtain ⟨ha,hb⟩ := SizeOK.pair_iff.mp hs
  exact SizeOK.pair_iff.mpr ⟨ha,SizeOK.rowSet hb (slackFields_size hm (SizeOK.pair_iff.mp ha).1 _)⟩

private theorem loadWrite_size {M : Nat} (hm : 1<M) {s : CoefCursor} (hs : SizeOK M s.1) :
    SizeOK M (loadWrite s).1 := by
  obtain ⟨ha,hb⟩ := SizeOK.pair_iff.mp hs
  exact SizeOK.pair_iff.mpr ⟨ha,SizeOK.rowSet hb (loadFields_size hm (SizeOK.pair_iff.mp ha).1 _)⟩

private def coefEnvelope : Envelope where
  eval m k := m+k+2
  mono := by intro m n i j hm hi; omega
  covers := by intro m k; omega
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    infer_instance

def coefBound : IterationBound coefBody where
  cap := coefEnvelope
  inv m k s := SizeOK (m+2) s.1 ∧ s.2 < m+k+2
  start := by
    intro m x hx
    obtain ⟨h₁,h₂⟩ := SizeOK.pair_iff.mp hx
    have h₂' := SizeOK.nat_iff.mp h₂
    exact ⟨h₁.widen (by omega),by omega⟩
  step := by
    intro m k x y j hx hr
    unfold coefBody Kernel.branch Kernel.act at hr
    rcases hr with ⟨_,_,⟨rfl,_⟩,_⟩|⟨_,_,hr,_⟩
    · exact ⟨flowWrite_size (by omega) hx.1,by unfold flowWrite; omega⟩
    · rcases hr with ⟨_,_,⟨rfl,_⟩,_⟩|⟨_,_,⟨rfl,_⟩,_⟩
      · exact ⟨slackWrite_size (by omega) hx.1,by unfold slackWrite; omega⟩
      · exact ⟨loadWrite_size (by omega) hx.1,by unfold loadWrite; omega⟩
  fits := by
    intro m k x hm hx
    refine SizeOK.pair_iff.mpr ⟨hx.1.widen ?_,SizeOK.nat_iff.mpr hx.2⟩
    change m+2 ≤ m+k+2
    omega

noncomputable def coefBodyTree : InvariantProgram coefBody :=
  .branch _ (.infer _) (.branch _ (.infer _) (.infer _))
noncomputable def explicitCoefPrepTree : InvariantProgram coefPrepare.kernel :=
  .expand coefPrep_expand
    (.thenDo (.thenDo (.infer _)
      (.thenDo (.infer _) (.thenDo (.loop _ coefBound coefBodyTree) (.infer _)))) (.infer _))

end BlockFlow.Impl.BuildWords.BuilderFrame
