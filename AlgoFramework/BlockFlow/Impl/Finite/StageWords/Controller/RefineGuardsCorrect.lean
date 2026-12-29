import BlockFlow.Impl.Finite.StageWords.Controller.Refine
import BlockFlow.Impl.Finite.OuterPowerCap
import BlockFlow.Impl.Finite.StageWords.Controller.BuilderFrameCorrect

/-! The physical scans check exactly the original finite
provider's point and graph predicates on the actual arrays.
The common public cap is sufficient for each tested power. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Impl.Settings BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open BlockFlow.MaxFlow.Input

variable {n m J : ℕ}

-- Sketch: The flattened intervals enumerate precisely all primal
-- and price entries of the represented point.
theorem pointFlag_source (p : PointData n m J) (W : ℕ) :
    pointFlag (encodePoint p) (2^W)=(pointGuardPlan p W).value := by
  apply Bool.eq_iff_iff.mpr
  rw [pointGuardPlan_value]
  simp only [pointFlag,encodePoint,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  have hp : (∀ z∈List.ofFn (primalRead p),z ≤ 2^W) ↔
      ∀ i,NatFits (p.primalNum i) W := by
    constructor
    · intro h i
      rcases i with e | (e | j)
      · exact h _ (List.mem_ofFn.mpr ⟨Fin.castAdd (m+J) e,by simp only [primalRead,Fin.addCases_left,Fin.addCases_right,PointData.primalNum]⟩)
      · exact h _ (List.mem_ofFn.mpr ⟨Fin.natAdd m (Fin.castAdd J e),by simp only [primalRead,Fin.addCases_left,Fin.addCases_right,PointData.primalNum]⟩)
      · exact h _ (List.mem_ofFn.mpr ⟨Fin.natAdd m (Fin.natAdd m j),by simp only [primalRead,Fin.addCases_left,Fin.addCases_right,PointData.primalNum]⟩)
    · intro h z hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      refine Fin.addCases ?_ ?_ i
      · intro e; simpa only [primalRead,Fin.addCases_left,PointData.primalNum,NatFits] using h (.inl e)
      · intro e; refine Fin.addCases ?_ ?_ e
        · intro e; simpa only [primalRead,Fin.addCases_left,Fin.addCases_right,PointData.primalNum,NatFits] using h (.inr (.inl e))
        · intro j; simpa only [primalRead,Fin.addCases_right,PointData.primalNum,NatFits] using h (.inr (.inr j))
  have hy : (∀ z∈List.ofFn (priceRead p),magnitude z ≤ 2^W) ↔ p.PriceBound (2^W) := by
    constructor
    · intro h i
      rcases i with v | (e | j)
      · exact h _ (List.mem_ofFn.mpr ⟨Fin.castAdd (m+J) v,by simp only [priceRead,Fin.addCases_left,Fin.addCases_right,PointData.priceNum]⟩)
      · exact h _ (List.mem_ofFn.mpr ⟨Fin.natAdd n (Fin.castAdd J e),by simp only [priceRead,Fin.addCases_left,Fin.addCases_right,PointData.priceNum]⟩)
      · exact h _ (List.mem_ofFn.mpr ⟨Fin.natAdd n (Fin.natAdd m j),by simp only [priceRead,Fin.addCases_left,Fin.addCases_right,PointData.priceNum]⟩)
    · intro h z hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      refine Fin.addCases ?_ ?_ i
      · intro v; simpa only [priceRead,Fin.addCases_left,PointData.priceNum] using h (.inl v)
      · intro e; refine Fin.addCases ?_ ?_ e
        · intro e; simpa only [priceRead,Fin.addCases_left,Fin.addCases_right,PointData.priceNum] using h (.inr (.inl e))
        · intro j; simpa only [priceRead,Fin.addCases_right,PointData.priceNum] using h (.inr (.inr j))
  rw [hp,hy]
  rfl

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (cfg : Config) (xs : List ℕ) (i : ℕ)

def sourceConfig : Configured := (cfg,sourceState P b S {c with point:=q} xs i)

theorem source_ell : ell (sourceConfig P b S c q cfg xs i)=b.ell := rfl

theorem source_m : Refine.m (sourceConfig P b S c q cfg xs i)=P.redEdges := rfl

theorem source_n : Refine.n (sourceConfig P b S c q cfg xs i)=P.n := rfl

theorem source_S : Refine.S (sourceConfig P b S c q cfg xs i)=S := rfl

/-- A named caller's exponent below the global cap yields
its exact mathematical dyadic word. -/
theorem source_power (e : ℕ) (hC : 2^e ≤ cfg.2.2) :
    power (sourceConfig P b S c q cfg xs i) e=2^e := by
  unfold power Library.cappedPower
  exact min_eq_right hC

-- Sketch: The public physical point cap is one of the named
-- bounds covered by the actual global cap.
theorem source_pointCap (he : 1 ≤ b.ell) (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1) ≤ cfg.2.2) :
    pointCap (sourceConfig P b S c q cfg xs i)=2^(pointBits cfg.1 b.ell cfg.2.1) := by
  change power (sourceConfig P b S c q cfg xs i) (pointBits cfg.1 b.ell cfg.2.1)=_
  exact source_power P b S c q cfg xs i _
    ((Nat.pow_le_pow_right (by decide) (outerCapBits_bounds cfg.1 b.ell cfg.2.1 he).point).trans hC)

theorem source_pointFlag (he : 1 ≤ b.ell) (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1) ≤ cfg.2.2) :
    pointFlag (sourceConfig P b S c q cfg xs i).2.1.2.2.1 (pointCap (sourceConfig P b S c q cfg xs i))=
      (pointGuardPlan q (pointBits cfg.1 b.ell cfg.2.1)).value := by
  rw [source_pointCap P b S c q cfg xs i he hC]
  exact pointFlag_source q _

-- Sketch: Substitute the exact two packed split-grid numerator
-- intervals and both covered public powers into the scan.
theorem source_splitFlag (he : 1 ≤ b.ell) (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1) ≤ cfg.2.2) :
    splitFlag (sourceConfig P b S c q cfg xs i)=(splitGuardPlan q S b.ell).value := by
  let x := sourceConfig P b S c q cfg xs i
  have hE := (outerCapBits_bounds cfg.1 b.ell cfg.2.1 he).hierarchy
  have hz : power x (25*ell x)=2^(25*b.ell) := source_power P b S c q cfg xs i _
    ((Nat.pow_le_pow_right (by decide) (by omega : 25*b.ell ≤ outerCapBits cfg.1 b.ell cfg.2.1)).trans hC)
  have hB : power x (35*ell x)=2^(35*b.ell) := source_power P b S c q cfg xs i _
    ((Nat.pow_le_pow_right (by decide) hE).trans hC)
  change splitFlag x=_
  unfold splitFlag
  dsimp only
  rw [hz,hB,source_S P b S c q cfg xs i]
  change (decide (0<S) && (Split.nums (BuilderRows.sourceInput P b S c q)).all _) = _
  rw [Split.source_nums P b S c q]
  apply Bool.eq_iff_iff.mpr
  rw [splitGuardPlan_value]
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,BlockFlow.Impl.Online.bound]
  constructor
  · rintro ⟨hS,h⟩
    exact ⟨hS,fun e => h _ (List.mem_ofFn.mpr ⟨e,rfl⟩)⟩
  · rintro ⟨hS,h⟩
    refine ⟨hS,fun u hu => ?_⟩
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hu
    exact h e

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
