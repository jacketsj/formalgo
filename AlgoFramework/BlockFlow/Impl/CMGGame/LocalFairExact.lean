import BlockFlow.Impl.CMGGame.LocalFairWords
import BlockFlow.Impl.CMGGame.NaturalCapsBlocks
import BlockFlow.Impl.Fair.PairWords.Callback

/-! Canonical local capacity reduction feeds the same compact fair
request, with the actual materialized graph and edge-cut tables.
The returned flow and its common denominator are those of the
rational hierarchy provider. -/
namespace BlockFlow.Impl.CMGGame.LocalFairWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Fair PairWords BlockFlow.Gen.BinaryRounding
open BlockFlow.Impl.CMGPrep.NaturalDegree

-- Sketch: The common-grid capacity numerator column is reduced
-- coordinate by coordinate to its exact canonical rational encoding.
theorem capColumn {m : Nat} (x : NaturalCapsWords.Input) (c : Fin m → ℚ)
    (h : (NaturalCapsWords.output x).2.map (numValue (NaturalCapsWords.grid x))=List.ofFn c) :
    NaturalCapsWords.capWords (NaturalCapsWords.output x)=List.ofFn (encode ∘ c) := by
  rw [show NaturalCapsWords.capWords (NaturalCapsWords.output x)=ScaleBatch.values ((NaturalCapsWords.output x).2,1,NaturalCapsWords.grid x) from rfl,ScaleBatch.values_encode]
  simp only [Nat.cast_one,one_mul]
  rw [show ((NaturalCapsWords.output x).2.map (fun u : Nat => encode ((u:ℚ)/NaturalCapsWords.grid x)))=((NaturalCapsWords.output x).2.map (numValue (NaturalCapsWords.grid x))).map encode from by rw [List.map_map]; rfl,h,List.map_ofFn]

variable {n m L B a E w r W : Nat}

-- Sketch: Reduction is pointwise canonical. The auxiliary
-- rows and shared public fields are already in packing order.
theorem fairRequest_eq (x : Input) (g : Euler.Input (n+3) (m+(n+(n+n))))
    (rows : RowData (n+3) (m+(n+(n+n))) L) (c : Fin (m+(n+(n+n))) → ℚ) (ε q : ℚ)
    (hg : NaturalCapsWords.grid x.1=E)
    (hc : (NaturalCapsWords.output x.1).2.map (numValue E)=List.ofFn c)
    (hs : x.2.1=(ArcRowsWords.sourceInput g,(ProgressWords.raw (storedGraph g) rows (CorrectionWords.Data.mask (n+3))).2))
    (hp : x.2.2=((n+1,n+2,encode ε,encode q,(publicCounts B a).outer),2^(Trace.fairMassBits w (publicCounts B a)),2^W,(publicCounts B a).residual,(publicCounts B a).correction)) :
    fairRequest x = Retained.input
      ((Callback.request g rows c ε q E).data (publicCounts B a) w W) := by
  have hcap : NaturalCapsWords.capWords (NaturalCapsWords.output x.1)=List.ofFn (encode ∘ c) := capColumn _ _ (by rwa [hg])
  change (NaturalCapsWords.grid x.1,NaturalCapsWords.capWords (NaturalCapsWords.output x.1),x.2.1.1,x.2.1.2,x.2.2)=_
  rw [hg,hcap,hs,hp]
  rfl

-- Sketch: The retained region pays for an owned copy of
-- its sparse rows once, independently of its final status.
theorem callback_work (x : Input) (g : Euler.Input (n+3) (m+(n+(n+n))))
    (rows : RowData (n+3) (m+(n+(n+n))) L) (c : Fin (m+(n+(n+n))) → ℚ) (ε q : ℚ)
    (h : Schedule.Bounds (Callback.request g rows c ε q E) (publicCounts B a) w r W)
    (hg : NaturalCapsWords.grid x.1=E)
    (hc : (NaturalCapsWords.output x.1).2.map (numValue E)=List.ofFn c)
    (hs : x.2.1=(ArcRowsWords.sourceInput g,(ProgressWords.raw (storedGraph g) rows (CorrectionWords.Data.mask (n+3))).2))
    (hp : x.2.2=((n+1,n+2,encode ε,encode q,(publicCounts B a).outer),2^(Trace.fairMassBits w (publicCounts B a)),2^W,(publicCounts B a).residual,(publicCounts B a).correction)) :
    let p := (Callback.request g rows c ε q E).data (publicCounts B a) w W
    work x ≤ NaturalCapsWords.work x.1 + NaturalCapsWords.capWork (NaturalCapsWords.output x.1) +
      (1+Retained.copyPrice p+1+Packed.budget p w (publicCounts B a).outer)+3 := by
  intro p
  rw [work,fairRequest_eq x g rows c ε q hg hc hs hp]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (Retained.work_le h.valid)) le_rfl

-- Sketch: The capacity and geometry equalities identify the exact
-- machine request. The checked retained fair call supplies the
-- rational reply, deterministic denominator and flow cell bounds.
theorem callback_exact (x : Input) (g : Euler.Input (n+3) (m+(n+(n+n))))
    (rows : RowData (n+3) (m+(n+(n+n))) L) (c : Fin (m+(n+(n+n))) → ℚ) (ε q : ℚ)
    (h : Schedule.Bounds (Callback.request g rows c ε q E) (publicCounts B a) w r W)
    (hg : NaturalCapsWords.grid x.1=E)
    (hc : (NaturalCapsWords.output x.1).2.map (numValue E)=List.ofFn c)
    (hs : x.2.1=(ArcRowsWords.sourceInput g,(ProgressWords.raw (storedGraph g) rows (CorrectionWords.Data.mask (n+3))).2))
    (hp : x.2.2=((n+1,n+2,encode ε,encode q,(publicCounts B a).outer),2^(Trace.fairMassBits w (publicCounts B a)),2^W,(publicCounts B a).residual,(publicCounts B a).correction)) :
    ∃ y, evalRat (hierarchyFairCall g rows B a ε q c)=some y ∧ Callback.decode y (output x).2.1 ∧
      (output x).2.2=Grid.outputGrid E (m+(n+(n+n))) (publicCounts B a) ε ∧
      ∀ z, y=some z → Trace.Cells (output x).2.2 (Trace.fairMassBits w (publicCounts B a)) z.f := by
  let p := (Callback.request g rows c ε q E).data (publicCounts B a) w W
  have he : fairRequest x=Retained.input p := fairRequest_eq x g rows c ε q hg hc hs hp
  obtain ⟨⟨y,hy,hd,hg',hf⟩,_,_⟩ := Callback.retained g rows c ε q h
  change Callback.decode y (Retained.output (Retained.input p)).1.1 at hd
  change (Retained.output (Retained.input p)).1.2=Grid.outputGrid E _ (publicCounts B a) ε at hg'
  have hout : (output x).2=(Retained.output (Retained.input p)).1 := by rw [output_eq,← he]; rfl
  rw [hout,hg']
  exact ⟨y,hy,hd,rfl,hf⟩

end BlockFlow.Impl.CMGGame.LocalFairWords
