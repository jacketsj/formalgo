import BlockFlow.Impl.CMGGame.LocalCommitWords
import BlockFlow.Impl.CMGGame.LocalTargetExact
import BlockFlow.Impl.CMGPrep.MatchingWordsExact

/-! The final physical matching request reads the same clipped fair
cut and surviving left targets as the represented rational round.
The resulting removal mask is exactly the source Boolean union. -/
namespace BlockFlow.Impl.CMGGame.LocalCommitWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Impl.CMGPrep BlockFlow.Impl.Fair BlockFlow.Impl.Shortcut.StoreWords
open NaturalDegree RawFlowWordLink
variable {N M : Nat} (G : Digraph N M)
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

-- Sketch: Reading an original vertex of the auxiliary fair cut gives
-- its original membership bit. Terminal bits are never consulted.
theorem cut_read (f : FairData ℚ N M) (v : Fin N) :
    Coordinates.read (SweepWords.marks f.cut) v.val = if f.cut[(Fin.castAdd 3 v).val] then 1 else 0 := by
  have hv : v.val<N+3 := by omega
  simp [SweepWords.marks,Coordinates.read,hv]

-- Sketch: Each blocked bit clips the auxiliary cut to the parent,
-- each target uses the surviving left degree, and the old removal
-- mask unions with exactly those clipped cut bits.
theorem columns_exact (x : Input) (D : Nat) (w : Fin N → Nat) (on r a b : Fin N → Bool) (f : FairData ℚ N M)
    (hf : flags x=LocalFlagsWords.source w on r)
    (hcut : cut x=SweepWords.marks f.cut)
    (ha : NaturalCapsWords.active (caps x)=LocalFlagsWords.boolWords a)
    (hb : NaturalCapsWords.side (caps x)=LocalFlagsWords.boolWords b) :
    let blocked := f.blocked on
    let want (v : Fin N) := if a v && !b v && !blocked v then w v else 0
    (columns x).1.1.1.2=List.ofFn (maskWord ∘ blocked) ∧
    (columns x).1.1.2=List.ofFn want ∧ (columns x).1.2=LocalFlagsWords.boolWords (fun v => r v || blocked v) := by
  intro blocked want
  have hn : n x=N := congrArg LocalFlagsWords.n hf
  have hcommit : commitInput x=(LocalFlagsWords.source w on r,SweepWords.marks f.cut) := by
    unfold commitInput
    rw [hf,hcut]
  have ht : targetInput x=((LocalFlagsWords.source w on r,SweepWords.marks f.cut),LocalFlagsWords.boolWords a,LocalFlagsWords.boolWords b) := by
    unfold targetInput
    rw [hcommit,ha,hb]
  refine ⟨?_,?_,?_⟩
  · change (List.range (n x)).map (fun i=>if LocalFlagsWords.blocked (commitInput x) i then 1 else 0)=_
    rw [hn,hcommit]
    exact LocalFlagsWords.blocked_column w on r f
  · change LocalFlagsWords.targets (targetInput x)=_
    rw [ht]
    exact LocalFlagsWords.targets_fair w on r a b f
  · change LocalFlagsWords.removedTable (commitInput x)=_
    rw [hcommit]
    exact LocalFlagsWords.removed_fair w on r f

/-- The raw incidence cap is a product of the deterministic fair grid,
original-edge count, and declared raw magnitude. The reciprocal scale
has denominator at most twelve times the positive encoded numerator. -/
def rawCap (x : Input) := 2*m x*(fairGrid x*(12*(phi x).1.1+1)*x.2.2.2.2)

-- Sketch: The canonical reciprocal is a reduction of den/(12*num),
-- so its denominator is at most that product, with a total zero case.
theorem rawScale_den_le (u v : Nat) (hv : 0<v) : (rawScale ((u:ℚ)/v)).den≤12*u+1 := by
  have hv' : (v:ℚ)≠0 := by exact_mod_cast hv.ne'
  have he : rawScale ((u:ℚ)/v)=Rat.divInt (v:ℤ) (12*(u:ℤ)) := by
    rw [Rat.divInt_eq_div]
    push_cast
    unfold rawScale
    by_cases hu : u=0
    · simp [hu]
    · have hu' : (u:ℚ)≠0 := by exact_mod_cast hu
      field_simp
  rw [he,Rat.den_divInt]
  split
  · omega
  · have hh : (12*(u:ℤ)).natAbs=12*u := by rw [Int.natAbs_mul]; rfl
    rw [hh]; exact (Nat.div_le_self ..).trans (Nat.le_add_right ..)

-- Sketch: The copied endpoint table and three mask/target columns
-- identify the actual canonical matching request. The common-grid
-- matching theorem then observes its exact ordered result.
theorem matching_exact (x : Input) (D : Nat) (c : Fin M → Nat) (P : Fin N → Nat) (w : Fin N → Nat)
    (on r a b : Fin N → Bool) (f : FairData ℚ N M) (φ : ℚ) (u v : Nat)
    (hgraph : graph x=NaturalWeightsWords.source G D c P on)
    (hflags : flags x=LocalFlagsWords.source w on r)
    (hfair : fair x=(1,SweepWords.marks f.cut,List.ofFn (encode ∘ f.f)))
    (ha : NaturalCapsWords.active (caps x)=LocalFlagsWords.boolWords a)
    (hb : NaturalCapsWords.side (caps x)=LocalFlagsWords.boolWords b)
    (hphi : phi x=encode φ) (hnum : (phi x).1.1=u) (hφ : φ=(u:ℚ)/v) (hv : 0<v)
    (hD : 0<D) (hfD : 0<fairGrid x)
    (hf : ∀ e, Denom (fairGrid x) (f.f e))
    (hm : ∀ e, |RawFlowWordLink.rawFlow G φ f.f (f.blocked on) e|≤x.2.2.2.2)
    (hscale : RawScaleWord.scale (RawScaleWord.output (x.2.2.2.1,encode φ))=(1,encode (rawScale φ))) :
    let left (z : Fin N) := a z && !b z && !(f.blocked on z)
    ∃ out, evalRat (greedyMatchingM G φ f.f (f.blocked on) left (numValue D ∘ w))=some (some out) ∧
      (matchingStage (columns x)).1=replyWords out ∧
      (columns x).1.2=LocalFlagsWords.boolWords (fun z => r z || f.blocked on z) := by
  intro left
  let want (z : Fin N) := if left z then w z else 0
  have hcut : cut x=SweepWords.marks f.cut := congrArg (fun q : PairWords.Output => q.2.1) hfair
  obtain ⟨hblocked,hwant,hremoved⟩ := columns_exact x D w on r a b f hflags hcut ha hb
  have hn : n x=N := congrArg LocalFlagsWords.n hflags
  have hm' : m x=M := congrArg NaturalWeightsWords.m hgraph
  have hends : (columns x).2=List.ofFn (fun e => ((G.tail e).val,(G.head e).val)) := by
    change (List.range (m x)).map (Coordinates.read (NaturalWeightsWords.ends (graph x)))=_
    rw [hm',hgraph]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hi' : i < M := by simpa using hj
      simp [NaturalWeightsWords.source,NaturalWeightsWords.ends,Coordinates.read,hi']
  have hD' : NaturalWeightsWords.D (graph x)=D := congrArg NaturalWeightsWords.D hgraph
  have hraw : 2*M*(rawGrid (fairGrid x) φ*x.2.2.2.2)≤rawCap x := by
    unfold rawGrid rawCap
    have hd := rawScale_den_le u v hv
    rw [← hφ] at hd
    rw [hm',hnum]
    have hmul := Nat.mul_le_mul_right (fairGrid x) hd
    have he : (12*u+1)*fairGrid x=fairGrid x*(12*u+1) := Nat.mul_comm ..
    rw [← he]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmul)
  have htarget (z : Fin N) : (want z:ℝ)/(24*D:ℕ)=if left z then (numValue D (w z):ℝ)/24 else 0 := by
    have hd : (D:ℝ)≠0 := by exact_mod_cast hD.ne'
    unfold want
    split <;> simp [numValue] <;> field_simp
  obtain ⟨out,ho,hout⟩ := MatchingWords.matching_exact G x.2.2.2.1 (fairGrid x) (rawCap x) (24*D) x.2.2.2.2 φ f.f (f.blocked on) left (numValue D ∘ w) want hfD (by positivity) hf hm hraw htarget hscale
  have hassemble : (assemble (columns x)).1=MatchingWords.source G x.2.2.2.1 (fairGrid x) (rawCap x) (24*D) φ f.f (f.blocked on) want := by
    change ((x.2.2.2.1,phi x),(fairGrid x,rawCap x,n x,m x,(columns x).2,(columns x).1.1.1.2,(fair x).2.2),(24*NaturalWeightsWords.D (graph x),(columns x).1.1.2))=_
    rw [hphi,hn,hm',hends,hblocked,hfair,hD',hwant]
    rfl
  refine ⟨out,ho,?_,hremoved⟩
  change MatchingWords.output (assemble (columns x)).1=_
  rwa [hassemble]

end BlockFlow.Impl.CMGGame.LocalCommitWords
