import BlockFlow.Applications.Circuit.Precision.Ratio.Packet
import MachineKit.OwnedTabulateRegion
import MachineKit.VerifiedRegionWork
import Engine.ListWork

namespace BlockFlow.Applications.Circuit.Precision.Rational
open Engine Engine.Library FloatWords Precision.Physical Precision.Physical.Width
open FloatWords.Ratio Gen.Curvature MachineKit.Control
open Formalgo Formalgo.Lib.IR

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 2000000

-- Stackless scalar converter; reuse the original exact plan except
-- for the independently verified bounded-word quotient.
def mobileRatio : Algorithm Ratio.convert :=
  (((numPlan.thenDo denPlan).thenDo alignPlan).thenDo
    (mobileDivisionPlan.prepare (fun x : PowerFrame =>
      aligned x.2.2.1 x.2.1 x.1 x.2.2.2))).congr (fun _=>rfl)

theorem mobileRatio_cost (x : RatInput) : mobileRatio.cost x≤convertWork x := by
  let k := x.2.1.log2
  let l := x.2.2.log2
  let p := powerInput k l x
  let a := cappedPower p.1 p.2
  have ha : a ≤ max x.2.1 x.2.2 := cappedPower_le _ _
  have hd := mobile_division_cost (aligned k l a x)
  have hlog := Nat.log_mono_right (b:=2) (dividend_bound x k l a ha)
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two] at hlog
  change ((1+Library.log2.cost x.2.1)+(1+Library.log2.cost x.2.2))+
    (1+cappedPowerLogPlan.cost p)+(1+mobileDivisionPlan.cost (aligned k l a x)) ≤ _
  rw [cappedPowerLogPlan_cost]
  change ((1+(2*x.2.1.log2+3))+(1+(2*x.2.2.log2+3)))+
    (1+(2*((max x.2.1 x.2.2).log2+1)+3))+
    (1+mobileDivisionPlan.cost (aligned k l a x)) ≤ _
  unfold convertWork divWork finishWork at *
  omega

def mobileSource : Algorithm sourceConvert := mobileRatio.prepare sourceInput

theorem mobileSource_cost (x : Nat × SignedRatio.Ratio) : mobileSource.cost x ≤ sourceWork x :=
  Nat.add_le_add_left (mobileRatio_cost _) _

noncomputable def mobileSourceTree : InvariantProgram mobileSource.kernel := .infer _
noncomputable def mobileSourceCode := compile_invariant_region(mobileSourceTree)
noncomputable def mobileSourceRegion : VerifiedRegion sourceConvert :=
  VerifiedRegion.ofBound mobileSource mobileSourceCode sourceWork mobileSource_cost

abbrev InputJob := Nat × Nat × List SignedRatio.Ratio
abbrev RowJob := Nat × Nat × List RatRow
abbrev InputAt := InputJob × Nat
abbrev RowAt := RowJob × Nat

def inputEntry (x : InputJob) (i : Nat) := sourceConvert (x.2.1, x.2.2.getD i default)
def rowEntry (x : RowJob) (i : Nat) := normalizeRow x.2.1 (x.2.2.getD i default)

def inputPrepare (x : InputAt) := ((x.1.2.1,x.1.2.2.getD x.2 default),x)
noncomputable def inputKeepRegion : VerifiedRegion (fun x : InputAt => (x,inputEntry x.1 x.2)) :=
  (((verified_action(inputPrepare)).thenDo (mobileSourceRegion.first InputAt)).thenDo
    (verified_action(fun z : Words×InputAt => (z.2,z.1)))).congr (fun _=>rfl)

noncomputable def inputKeepTree : InvariantProgram inputKeepRegion.plan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain mobileSourceCode mobileSourceTree InputAt)) (.infer _)

-- Row normalization calls the same scalar region on the original
-- rational literal field, then installs the converted constant only
-- when the tag is a literal. All fields are preserved otherwise.
def rowPrepare (x : RowAt) :=
  ((x.1.2.1,(x.1.2.2.getD x.2 default).2.2.2),(x.1.2.2.getD x.2 default,x))

def rowPublish (z : Words × RatRow × RowAt) : RowAt × Row :=
  (z.2.2,if z.2.1.1=1 then (z.2.1.1,z.2.1.2.1,z.2.1.2.2.1,z.1)
    else (z.2.1.1,z.2.1.2.1,z.2.1.2.2.1,zeroWord))

noncomputable def rowKeepRegion : VerifiedRegion (fun x : RowAt => (x,rowEntry x.1 x.2)) :=
  (((verified_action(rowPrepare)).thenDo (mobileSourceRegion.first (RatRow×RowAt))).thenDo
    (verified_action(rowPublish))).congr (fun _=>rfl)

noncomputable def rowKeepTree : InvariantProgram rowKeepRegion.plan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain mobileSourceCode mobileSourceTree (RatRow×RowAt))) (.infer _)

theorem input_keep_cost (x : InputAt) : inputKeepRegion.plan.cost x =
    sourceWork (x.1.2.1,x.1.2.2.getD x.2 default)+2 := by
  simp only [inputKeepRegion,VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost,VerifiedRegion.action_cost,mobileSourceRegion,
    VerifiedRegion.ofBound_cost,inputPrepare]
  omega

theorem row_keep_cost (x : RowAt) : rowKeepRegion.plan.cost x =
    sourceWork (x.1.2.1,(x.1.2.2.getD x.2 default).2.2.2)+2 := by
  simp only [rowKeepRegion,VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost,VerifiedRegion.action_cost,mobileSourceRegion,
    VerifiedRegion.ofBound_cost,rowPrepare]
  omega

noncomputable def inputBound : OutputBound (fun x : InputAt => (x,inputEntry x.1 x.2)) :=
  Classical.choice (inputKeepRegion.code.outputBound (ht:=inputKeepRegion.growth) inputKeepRegion.plan.correct)

noncomputable def rowBound : OutputBound (fun x : RowAt => (x,rowEntry x.1 x.2)) :=
  Classical.choice (rowKeepRegion.code.outputBound (ht:=rowKeepRegion.growth) rowKeepRegion.plan.correct)

def inputList (x : InputJob) := (List.range x.1).map (inputEntry x)
def rowList (x : RowJob) := (List.range x.1).map (rowEntry x)

private theorem range_map {A B : Type} [Inhabited A] (xs : List A) (f : A→B) :
    (List.range xs.length).map (fun i=>f (xs.getD i default))=xs.map f := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.length_map,List.length_range] at hi
    simp only [List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi,Option.getD_some]

noncomputable def inputListPlan : Algorithm inputList :=
  (OwnedTabulate.plan inputEntry inputKeepRegion.plan Prod.fst).map Prod.snd

noncomputable def rowListPlan : Algorithm rowList :=
  (OwnedTabulate.plan rowEntry rowKeepRegion.plan Prod.fst).map Prod.snd

instance : Growth inputListPlan.cost := by
  letI := inputKeepRegion.growth
  change Growth (fun x : InputJob => x.1+1+OwnedTabulate.traverseWork inputEntry inputKeepRegion.plan Prod.fst x+1)
  unfold OwnedTabulate.traverseWork
  infer_instance

instance : Growth rowListPlan.cost := by
  letI := rowKeepRegion.growth
  change Growth (fun x : RowJob => x.1+1+OwnedTabulate.traverseWork rowEntry rowKeepRegion.plan Prod.fst x+1)
  unfold OwnedTabulate.traverseWork
  infer_instance

theorem input_list_cost (S : Nat) (xs : List SignedRatio.Ratio) :
    inputListPlan.cost (xs.length,S,xs) ≤ (xs.map (fun a=>sourceWork (S,a)+7)).sum+5 := by
  change ((OwnedTabulate.plan inputEntry inputKeepRegion.plan Prod.fst).cost (xs.length,S,xs))+1≤_
  rw [OwnedTabulate.plan_cost]
  unfold OwnedTabulate.traverseWork
  simp_rw [input_keep_cost]
  change xs.length+1+((List.range xs.length).map (fun i=>sourceWork (S,xs.getD i default)+2+4)).sum+3+1≤_
  rw [show (fun i=>sourceWork (S,xs.getD i default)+2+4)=
    (fun i=>sourceWork (S,xs.getD i default)+6) by funext i; rfl,
    range_map xs (fun a=>sourceWork (S,a)+6)]
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem row_list_cost (S : Nat) (xs : List RatRow) :
    rowListPlan.cost (xs.length,S,xs) ≤ (xs.map (fun a=>sourceWork (S,a.2.2.2)+7)).sum+5 := by
  change ((OwnedTabulate.plan rowEntry rowKeepRegion.plan Prod.fst).cost (xs.length,S,xs))+1≤_
  rw [OwnedTabulate.plan_cost]
  unfold OwnedTabulate.traverseWork
  simp_rw [row_keep_cost]
  change xs.length+1+((List.range xs.length).map (fun i=>sourceWork (S,(xs.getD i default).2.2.2)+2+4)).sum+3+1≤_
  rw [show (fun i=>sourceWork (S,(xs.getD i default).2.2.2)+2+4)=
    (fun i=>sourceWork (S,(xs.getD i default).2.2.2)+6) by funext i; rfl,
    range_map xs (fun a=>sourceWork (S,a.2.2.2)+6)]
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons] at *
    omega

noncomputable def inputListTree : InvariantProgram inputListPlan.kernel :=
  .thenDo (OwnedTabulate.tree inputEntry inputKeepRegion.plan Prod.fst
    inputKeepRegion.code inputKeepTree inputBound) (.infer _)

noncomputable def rowListTree : InvariantProgram rowListPlan.kernel :=
  .thenDo (OwnedTabulate.tree rowEntry rowKeepRegion.plan Prod.fst
    rowKeepRegion.code rowKeepTree rowBound) (.infer _)

noncomputable def inputListCode := compile_invariant_region(inputListTree)
noncomputable def rowListCode := compile_invariant_region(rowListTree)

noncomputable def inputListRegion : VerifiedRegion inputList :=
  VerifiedRegion.ofPlan inputListPlan inputListCode

noncomputable def rowListRegion : VerifiedRegion rowList :=
  VerifiedRegion.ofPlan rowListPlan rowListCode


abbrev AfterInputs := List Words × Header × List RatRow
abbrev AfterRows := List Row × Header × List Words

def prepareInputs (x : Packet) : InputJob × Header × List RatRow :=
  ((x.2.1.length,x.1.2.1,x.2.1),x.1,x.2.2)

def prepareRows (x : AfterInputs) : RowJob × Header × List Words :=
  ((x.2.2.length,x.2.1.2.1,x.2.2),x.2.1,x.1)

def finishPacket (x : AfterRows) : Static := (x.2.1,x.2.2,x.1)

-- Separate counted tabulations retain each input list in its
-- own region, with the other fields moved through the frame.
noncomputable def normalizeRegion : VerifiedRegion normalizePacket :=
  (((((verified_action(prepareInputs)).thenDo (inputListRegion.first (Header×List RatRow))).thenDo
    (verified_action(prepareRows))).thenDo (rowListRegion.first (Header×List Words))).thenDo
    (verified_action(finishPacket))).congr (fun x=>by
      unfold prepareInputs prepareRows finishPacket normalizePacket inputList rowList inputEntry rowEntry
      dsimp only
      rw [range_map x.2.1 (fun a=>sourceConvert (x.1.2.1,a)),range_map x.2.2 (normalizeRow x.1.2.1)])

noncomputable def answerRegion : VerifiedRegion answer :=
  normalizeRegion.thenDo verifiedEvaluator.region

def normalizeWork (x : Packet) :=
  (x.2.1.map (fun a=>sourceWork (x.1.2.1,a)+7)).sum+
    (x.2.2.map (fun a=>sourceWork (x.1.2.1,a.2.2.2)+7)).sum+13

theorem normalize_cost (x : Packet) : normalizeRegion.plan.cost x≤normalizeWork x := by
  simp only [normalizeRegion,VerifiedRegion.thenDo_cost,VerifiedRegion.congr_cost,
    VerifiedRegion.first_cost,VerifiedRegion.action_cost,VerifiedRegion.ofPlan_cost,
    inputListRegion,rowListRegion]
  have hi := input_list_cost x.1.2.1 x.2.1
  have hr := row_list_cost x.1.2.1 x.2.2
  unfold normalizeWork prepareInputs prepareRows
  dsimp only
  omega

private theorem sum_map_bound {A : Type} (xs : List A) (f g : A→Nat)
    (h : ∀ a∈xs,f a≤g a) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun a ha=>h a (by simp [ha])))

-- Sketch: each original row contributes at most the bit-work
-- envelope of the represented numerator and denominator. The
-- retained array controller charges allocation and all loop tests.
theorem normalize_bits {J W : Nat} (b Q : Nat) (c : Circuit J) (rs : List RatRow)
    (hrows : RowsRep W c.dag rs) (input : Fin J→SignedRatio.Ratio)
    (hfit : ∀ j,SignedRatio.Fits (input j) W) :
    normalizeWork (packet b W Q c rs input)≤(J+c.size)*(4*b+14*W+50)+13 := by
  unfold normalizeWork
  change ((List.ofFn input).map (fun a=>sourceWork (scale b,a)+7)).sum+
    (rs.map (fun a=>sourceWork (scale b,a.2.2.2)+7)).sum+13 ≤ _
  have h1 := sum_map_bound (List.ofFn input) (fun a=>sourceWork (scale b,a)+7)
    (fun _=>4*b+14*W+50) (fun a ha=>by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      have h := source_bits b W (input j) (hfit j)
      omega)
  have h2 := sum_map_bound rs (fun a=>sourceWork (scale b,a.2.2.2)+7)
    (fun _=>4*b+14*W+50) (fun a ha=>by
      have h := source_bits b W a.2.2.2 (hrows.fits a ha)
      omega)
  simp only [List.map_const',List.sum_replicate,List.length_ofFn,hrows.length,nsmul_eq_mul] at h1 h2
  nlinarith only [h1,h2]

theorem answerRegion_cost :
    ∃ A : ℕ, ∀ {J W : Nat} (b Q : Nat) (c : Circuit J) (rs : List RatRow)
      (hrows : RowsRep W c.dag rs) (input : Fin J→SignedRatio.Ratio) (x : Fin J→ℝ)
      (_hx : ∀ j, SignedRatio.model (input j)=x j) (_hfit : ∀ j, SignedRatio.Fits (input j) W)
      (_hpos : x∈posOrthant) (_hs : c.SafeAtZero) (_hb : 1≤b) (_hQ : 1≤Q)
      (_hn : c.size≤Q) (_hdeg : ∀ i : Fin c.size,c.dag.degrees[i.val]≤Q),
      answerRegion.plan.cost (packet b W Q c rs input) ≤
        (J+c.size)*(4*b+14*W+50)+13+A*(J+c.size+1)*(2*b+2*Nat.clog 2 Q+4) := by
  obtain ⟨A,hA⟩ := Width.service
  refine ⟨A,?_⟩
  intro J W b Q c rs hrows input x hx hfit hpos hs hb hQ hn hdeg
  have ⟨_,he,hwork⟩ := hA b (2*W+1) hb c (literalRound b) (roundedInputs b input) x
      (rounded_rep b input x hx hpos) hs hpos (hrows.widths b) (rounded_width b input hfit) Q hQ hn hdeg
  have hn' := (normalize_cost (packet b W Q c rs input)).trans (normalize_bits b Q c rs hrows input hfit)
  simp only [answerRegion,VerifiedRegion.thenDo_cost]
  rw [normalize_packet b Q c rs input hrows]
  try dsimp only at hwork
  have hw : verifiedEvaluator.region.plan.cost (sourceStatic b
      (cap b (b+2*Nat.clog 2 Q+3) (2*W+1) c.size Q) c (literalRound b) (roundedInputs b input)) ≤
      A*(c.size+J+1)*(b+(b+2*Nat.clog 2 Q+3)+1) := by
    unfold total at hwork
    omega
  nlinarith only [hn',hw]

end BlockFlow.Applications.Circuit.Precision.Rational
