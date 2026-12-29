import Engine.FixedGridFlagAttemptProgram

/-!
# Universal raw-input charge for the complete flag attempt

The mathematical solver can provide tighter public limits using
`flag_cost`. For machine publication, use a bound valid on every
encoded input. The static table lengths are exactly the original
primitive array lengths, independent of column-heap values. The
initial numerical coordinates are zero and the root/predictor
controls are immutable.
-/

namespace Engine.FixedGrid.Storage.Attempt
open Formalgo Formalgo.Lib.IR Engine.WordMetric MachineKit.Control Engine.FixedGrid.Residual

private theorem fitFst {A B : Type} [Code A Nat] [Code B Nat]
    {C : Nat} {a : A} {b : B} (h : Fits C (a,b)) : Fits C a :=
  (prod_iff C a b).mp h |>.1

private theorem fitSnd {A B : Type} [Code A Nat] [Code B Nat]
    {C : Nat} {a : A} {b : B} (h : Fits C (a,b)) : Fits C b :=
  (prod_iff C a b).mp h |>.2

theorem table_lengths (x : Begin.Input) :
    (Begin.build x).1.1.1.length=x.1.2.1.1.length ∧
    (Begin.build x).1.1.2.1.length=x.1.2.1.2.length ∧
    (Begin.build x).1.1.2.2.length=x.1.1.2.length := by
  simp [Begin.build,Begin.setup,Launch.build,Launch.frame,Launch.split,Prepare.build,
    Prepare.data,Assemble.build,Assemble.separate,Segments.pack,Coordinates.tabulate,
    Segments.prefixEnds_length]

/-- Coordinate input-bit bound from the initial public words alone. -/
def rawBits (x : Begin.Input) : Nat := (4*(inputMetric x+2)^3).log2+1

def rawSupport (x : Begin.Input) : Nat := supportCap (Begin.build x).1.1

theorem rawLimits (x : Begin.Input) : Limits x (rawSupport x) (rawBits x) := by
  let C := inputMetric x+2
  let P := 4*C^3
  let p := x.2.1
  have hP : P ≤ 2^rawBits x := by
    unfold rawBits P C
    rw [Nat.log2_eq_log_two]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hC : 1 ≤ C := by unfold C; omega
  have hsq : C^2 ≤ C^3 := Nat.pow_le_pow_right hC (by decide)
  have hcub : C ≤ C^3 := by simpa using Nat.pow_le_pow_right hC (show 1 ≤ 3 by decide)
  have h0 : inputMetric x ≤ P := by
    change inputMetric x ≤ 4*C^3
    have hle : inputMetric x ≤ C := by unfold C; omega
    nlinarith only [hcub,hle]
  have hf := fitFst (fitSnd (fits_metric x))
  have hn : p.1 ≤ C := ((nat_iff _ _).mp (fitFst hf)).trans (Nat.le_add_right _ _)
  have hp : p.2.2.1 ≤ C :=
    ((nat_iff _ _).mp (fitFst (fitSnd (fitSnd hf)))).trans (Nat.le_add_right _ _)
  have hr : p.2.2.2.2.2.1 ≤ C :=
    ((nat_iff _ _).mp (fitFst (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd hf))))))).trans
      (Nat.le_add_right _ _)
  refine ⟨fun w hw => ((hf w hw).trans h0).trans hP,?_,?_,rowCount_le_supportCap _⟩
  · apply le_trans _ hP
    unfold priceNumeratorBound
    calc
      _ ≤ 2*C*C := by gcongr
      _ ≤ P := by unfold P; nlinarith
  · apply le_trans _ hP
    unfold responseNumeratorBound
    calc
      _ ≤ 2*C*C*C+C*C := by gcongr
      _ ≤ P := by unfold P; nlinarith

/-- Use the actual maximum stored support and immutable input bits,
including the explicit one-step charge for each draw pair. -/
def flagWork (x : Input) : Nat :=
  budget x.1.1 x.1.2.length (rawSupport x.1.1) (rawBits x.1.1)+x.1.2.length/2

theorem flagSolves : flagPlan.kernel.Solves (fun x y => y=flagResult x) flagWork :=
  flagPlan.correct.bound (fun x => flag_cost x (rawLimits x.1.1))

set_option synthInstance.maxHeartbeats 1000000 in
-- The setup bound projects only raw lengths and public dimensions.
set_option synthInstance.maxSize 4096 in
-- The setup input is a large product of primitive arrays.
instance beginWorkGrowth : Growth Begin.work := by
  unfold Begin.work LoadColumns.work
  dsimp only
  infer_instance

private theorem supportSum_le (s : Static) : storedSupport s ≤ s.1.length*s.2.1.length := by
  have h (xs : List Nat) : (xs.map (rowCount s)).sum ≤ xs.length*s.2.1.length := by
    induction xs with
    | nil => simp
    | cons i is ih =>
      have hi := rowCount_le_length s i
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  unfold storedSupport
  simpa only [List.length_range] using h (List.range s.1.length)

set_option maxHeartbeats 2000000 in
-- Verify the coarse polynomial envelope of the complete raw attempt.
set_option synthInstance.maxHeartbeats 1000000 in
-- Construct the polynomial envelope from the bounded primitive-input projections.
instance flagWorkGrowth : Growth flagWork := by
  have hg : Growth (fun x : Input => Begin.work x.1.1) :=
    Growth.comp Begin.work (fun x : Input => x.1.1)
      (fun x => Growth.MetricPath.le (u := fun x : Input => x.1.1) x)
  letI := hg
  apply Growth.of_le (g := fun x => Begin.work x.1.1+1000*(4*(inputMetric x+2)^3+2)^3)
  intro x
  let C := inputMetric x+2
  let Q := 4*C^3+2
  let y := x.1.1
  let e := (Begin.build y).1
  let s := rawSupport y
  let b := rawBits y
  have hC : 2 ≤ C := by unfold C; omega
  have hQ : C ≤ Q := by
    have hc : C ≤ C^3 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ C) (show 1 ≤ 3 by decide)
    unfold Q
    omega
  have hQ₂ : 2 ≤ Q := hC.trans hQ
  have hQ2 : Q ≤ Q^2 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ Q) (show 1 ≤ 2 by decide)
  have hQ3 : Q^2 ≤ Q^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hx : inputMetric y ≤ inputMetric x := Growth.MetricPath.le (u := fun x : Input => x.1.1) x
  have hb : b ≤ Q := by
    have hh : 4*(inputMetric y+2)^3 ≤ 4*C^3 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.add_le_add_right hx 2) _)
    have hlog := Nat.log2_le_self (4*(inputMetric y+2)^3)
    unfold b rawBits Q
    omega
  have hf := fits_metric x
  have hy := fitFst (fitFst hf)
  have htable := table_lengths y
  have htape := (list_iff _ _).mp (fitSnd (fitFst hf)) |>.1
  change x.1.2.length ≤ inputMetric x at htape
  have hrows := (list_iff _ _).mp (fitFst (fitFst (fitSnd (fitFst hy)))) |>.1
  change y.1.2.1.1.length ≤ inputMetric x at hrows
  have hentries := (list_iff _ _).mp (fitSnd (fitFst (fitSnd (fitFst hy)))) |>.1
  change y.1.2.1.2.length ≤ inputMetric x at hentries
  have hcols := (list_iff _ _).mp (fitSnd (fitFst (fitFst hy))) |>.1
  change y.1.1.2.length ≤ inputMetric x at hcols
  have hre : e.1.1.length ≤ Q := by
    change (Begin.build y).1.1.1.length ≤ Q
    rw [htable.1]; exact hrows.trans (by unfold C at hQ; omega)
  have hen : e.1.2.1.length ≤ Q := by
    change (Begin.build y).1.1.2.1.length ≤ Q
    rw [htable.2.1]; exact hentries.trans (by unfold C at hQ; omega)
  have hco : e.1.2.2.length ≤ Q := by
    change (Begin.build y).1.1.2.2.length ≤ Q
    rw [htable.2.2]; exact hcols.trans (by unfold C at hQ; omega)
  have hs : s ≤ Q := (supportCap_le_length _).trans hen
  have hsum := (supportSum_le e.1).trans (Nat.mul_le_mul hre hen)
  have hcontrol := fitSnd hy
  have hshape := fitFst (fitSnd hcontrol)
  have hparams := fitFst hcontrol
  have hsamp := fitFst (fitSnd (fitSnd hcontrol))
  have hh := (nat_iff _ _).mp (fitFst (fitSnd (fitSnd hshape)))
  have hH := (nat_iff _ _).mp (fitSnd (fitSnd hsamp))
  have hbis := (nat_iff _ _).mp
    (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd hparams))))))))
  change e.2.2.1.2.2.1 ≤ inputMetric x at hh
  change e.2.2.2.2.1.2.2 ≤ inputMetric x at hH
  change e.2.1.2.2.2.2.2.2.2.2 ≤ inputMetric x at hbis
  have hh' : e.2.2.1.2.2.1+1 ≤ Q := by unfold C at hQ; omega
  have hh'' : e.2.2.1.2.2.1 ≤ Q := (Nat.le_succ _).trans hh'
  have hH' : e.2.2.2.2.1.2.2 ≤ Q := by unfold C at hQ; omega
  have hbis' : e.2.1.2.2.2.2.2.2.2.2+1 ≤ Q := by unfold C at hQ; omega
  have hfee : trialFee e s b ≤ 400*Q^2 := by
    unfold trialFee
    dsimp only
    calc
      _ ≤ Q*(12*Q+93+4*Q)+Q*(12*Q+31)+14*Q+152+6*Q+2*Q+2*Q := by gcongr
      _ ≤ _ := by nlinarith only [hQ₂,hQ2]
  have hscan : scanBound e.1 b ≤ 100*Q^2 := by
    unfold scanBound
    calc
      _ ≤ 2*(Q*Q)+Q*(4*Q+24)+Q*(4*Q+40)+9 := by gcongr
      _ ≤ _ := by nlinarith only [hQ₂,hQ2]
  have hdraws : x.1.2.length/2 ≤ Q :=
    (Nat.div_le_self _ _).trans (htape.trans (by unfold C at hQ; omega))
  change Begin.work y+(x.1.2.length/2*(trialFee e s b+4)+5)+scanBound e.1 b+3+
    x.1.2.length/2 ≤ Begin.work y+1000*Q^3
  calc
    _ ≤ Begin.work y+(Q*(400*Q^2+4)+5)+100*Q^2+3+Q := by gcongr
    _ ≤ _ := by
      have hbound : Q*(400*Q^2+4)+5+100*Q^2+3+Q ≤ 1000*Q^3 := by
        nlinarith only [hQ₂,hQ2,hQ3]
      omega

end Engine.FixedGrid.Storage.Attempt
