import Engine.FixedGridCoordinateMetric

/-!
# Polynomial flat-trial work for arbitrary finite input

All coordinate numerators on the tape are bounded by the initial
coordinate cap and immutable root and price power controls. The
number of supported records in any selected row is bounded by
the maximum actual sparse interval. Consequently the complete loop
has a single polynomial work bound on every encoded input; a
sharper public bit/support bound can also be supplied directly.
-/

namespace Engine.FixedGrid.Storage

open Formalgo Formalgo.Lib.IR Engine.WordMetric MachineKit.Control

private theorem fitFst {A B : Type} [Code A Nat] [Code B Nat]
    {C : Nat} {a : A} {b : B} (h : Fits C (a,b)) : Fits C a :=
  (prod_iff C a b).mp h |>.1

private theorem fitSnd {A B : Type} [Code A Nat] [Code B Nat]
    {C : Nat} {a : A} {b : B} (h : Fits C (a,b)) : Fits C b :=
  (prod_iff C a b).mp h |>.2

theorem flatPrefix_coordinates (x : FlatTrialInput) (P : Nat)
    (hi : CoordinatesWithin P x.2.1)
    (hp : priceNumeratorBound x.1.2.2.1 ≤ P)
    (hr : responseNumeratorBound x.1.2.2.1 ≤ P) (i : Nat) :
    CoordinatesWithin P (flatPrefix x i).1 := by
  induction i with
  | zero => exact hi
  | succ i ih =>
    unfold flatPrefix
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact tick_coordinates ih hp hr _

theorem tickWork_le_coordinate_fee (z : TickInput) {s b : Nat}
    (hp : Fits (2^b) z.1.2.1) (ht : CoordinatesWithin (2^b) z.2.1.1)
    (hs : ∀ i : Nat, rowCount z.1.1 i ≤ s) :
    tickWork z ≤ trialFee z.1 s b := by
  let x := selectedInput z.1 z.2.1 z.2.2
  have he := selectedWork_le_coordinate_bits x hp ht
  have hm := Nat.mul_le_mul_right (12*b+93+4*(z.1.2.2.1.2.2.1+1))
    (hs (selectedBlock x))
  change selectedWork x ≤
    rowCount z.1.1 (selectedBlock x)*(12*b+93+4*(z.1.2.2.1.2.2.1+1))+
    (z.1.2.1.2.2.2.2.2.2.2.2+1)*(12*b+31)+14*b+130+6*(z.1.2.2.1.2.2.1+1) at he
  change 2*z.1.2.2.1.2.2.1+2*z.1.2.2.2.2.1.2.2+19+selectedWork x+3 ≤ _
  unfold trialFee
  dsimp only
  omega

/-- Every public numerical/provider bound is needed only at the
initial state and the immutable parameters. No reachable-state
premise is needed to use this work theorem. -/
theorem flatTrialPlan_cost_uniform (x : FlatTrialInput) {s b : Nat}
    (hparams : Fits (2^b) x.1.2.2.1) (hinit : CoordinatesWithin (2^b) x.2.1)
    (hp : priceNumeratorBound x.1.2.2.1 ≤ 2^b)
    (hr : responseNumeratorBound x.1.2.2.1 ≤ 2^b)
    (hs : ∀ i : Nat, rowCount x.1.2.1 i ≤ s) :
    flatTrialPlan.cost x ≤ (x.1.1.length/2)*(trialFee x.1.2 s b+4)+5 := by
  apply flatTrialPlan_cost_le
  intro i _
  exact tickWork_le_coordinate_fee _ hparams (flatPrefix_coordinates x _ hinit hp hr i) hs

/-- The maximum actual row interval allows a precise bound for
uniform row sparsity even when the table contains many blocks. -/
def supportCap (s : Static) : Nat :=
  ((List.range s.1.length).map (rowCount s)).foldr max 0

private theorem le_maxFold (xs : List Nat) {a : Nat} (ha : a∈xs) : a ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_max_left _ _
    · exact (ih ha).trans (le_max_right _ _)

theorem rowCount_le_supportCap (s : Static) (i : Nat) : rowCount s i ≤ supportCap s := by
  by_cases hi : i < s.1.length
  · apply le_maxFold
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  · unfold rowCount blockAt Storage.read Coordinates.read
    rw [List.getElem?_eq_none (by omega : s.1.length ≤ i)]
    change min 0 _ ≤ _
    simp

theorem supportCap_le_length (s : Static) : supportCap s ≤ s.2.1.length := by
  have h (xs : List Nat) : (xs.map (rowCount s)).foldr max 0 ≤ s.2.1.length := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons i is ih => exact max_le (rowCount_le_length s i) ih
  exact h _

private theorem within_metric {x : FlatTrialInput} :
    CoordinatesWithin (2*inputMetric x) x.2.1 := by
  have ht := fitFst (fitSnd (fits_metric x))
  have aux (p : Parts) (hp : Fits (inputMetric x) p) :
      magnitude p ≤ 2*inputMetric x := by
    have h₁ := (nat_iff _ _).mp (fitFst hp)
    have h₂ := (nat_iff _ _).mp (fitSnd hp)
    unfold magnitude
    omega
  refine ⟨fun r hr => aux r (((list_iff _ _).mp (fitFst ht)).2 r hr), ?_⟩
  exact fun z hz => aux z.1 (fitFst (((list_iff _ _).mp (fitFst (fitSnd ht))).2 z hz))

theorem CoordinatesWithin.widen {P Q : Nat} {t : Dynamic}
    (h : CoordinatesWithin P t) (hp : P ≤ Q) : CoordinatesWithin Q t :=
  ⟨fun r hr => (h.primal r hr).trans hp,fun z hz => (h.price z hz).trans hp⟩

/-- Universal coordinate envelope on arbitrary raw words.
It is cubic in the input metric and independent of tape length. -/
def trialCoordinateCap (x : FlatTrialInput) : Nat := 4*(inputMetric x+2)^3

def trialBits (x : FlatTrialInput) : Nat := (trialCoordinateCap x).log2+1

theorem trialCap_le_bits (x : FlatTrialInput) : trialCoordinateCap x ≤ 2^trialBits x := by
  unfold trialBits
  rw [Nat.log2_eq_log_two]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le

private theorem metric_le_cap (x : FlatTrialInput) : 2*inputMetric x ≤ trialCoordinateCap x := by
  let m := inputMetric x+2
  have hm : 1 ≤ m := by unfold m; omega
  have hm' : m ≤ m^3 := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ 3 by decide)
  change 2*inputMetric x ≤ 4*m^3
  have hm0 : inputMetric x ≤ m := by unfold m; omega
  nlinarith

private theorem trial_controls_le (x : FlatTrialInput) :
    priceNumeratorBound x.1.2.2.1 ≤ trialCoordinateCap x ∧
      responseNumeratorBound x.1.2.2.1 ≤ trialCoordinateCap x := by
  let C := inputMetric x+2
  let p := x.1.2.2.1
  have hf := fitFst (fitSnd (fitSnd (fitFst (fits_metric x))))
  have hn : p.1 ≤ C := ((nat_iff _ _).mp (fitFst hf)).trans (Nat.le_add_right _ _)
  have hpc : p.2.2.1 ≤ C :=
    ((nat_iff _ _).mp (fitFst (fitSnd (fitSnd hf)))).trans (Nat.le_add_right _ _)
  have hrc : p.2.2.2.2.2.1 ≤ C :=
    ((nat_iff _ _).mp
      (fitFst (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd hf))))))).trans (Nat.le_add_right _ _)
  have hC : 1 ≤ C := by unfold C; omega
  have hc : C^2 ≤ C^3 := Nat.pow_le_pow_right hC (by decide)
  constructor
  · unfold priceNumeratorBound trialCoordinateCap
    change 2*p.1*p.2.2.1 ≤ 4*C^3
    calc
      _ ≤ 2*C*C := by gcongr
      _ ≤ _ := by nlinarith
  · unfold responseNumeratorBound trialCoordinateCap
    change 2*p.1*p.1*p.2.2.2.2.2.1+p.1*p.2.2.2.2.2.1 ≤ 4*C^3
    calc
      _ ≤ 2*C*C*C+C*C := by gcongr
      _ ≤ _ := by nlinarith

/-- Public flat-trial charge; this formula is used only as a resource
bound and need not be computed by the numerical machine. -/
def flatTrialWork (x : FlatTrialInput) : Nat :=
  (x.1.1.length/2)*(trialFee x.1.2 (supportCap x.1.2.1) (trialBits x)+4)+5

theorem flatTrialPlan_cost_bound (x : FlatTrialInput) : flatTrialPlan.cost x ≤ flatTrialWork x := by
  have hC := trialCap_le_bits x
  have hm := (metric_le_cap x).trans hC
  have hp := fitFst (fitSnd (fitSnd (fitFst (fits_metric x))))
  apply flatTrialPlan_cost_uniform
  · exact fun w hw => (hp w hw).trans (by omega)
  · exact within_metric.widen hm
  · exact (trial_controls_le x).1.trans hC
  · exact (trial_controls_le x).2.trans hC
  · exact rowCount_le_supportCap _

instance trialCapGrowth : Growth trialCoordinateCap := by
  unfold trialCoordinateCap
  infer_instance

instance trialBitsGrowth : Growth trialBits := by
  unfold trialBits
  infer_instance

instance flatTrialWorkGrowth : Growth flatTrialWork := by
  apply Growth.of_le (g := fun x => 400*(trialCoordinateCap x+2)^3)
  intro x
  let M := trialCoordinateCap x+2
  have hM : 2 ≤ M := by unfold M; omega
  have hC := metric_le_cap x
  have hf := fits_metric x
  have he := fitSnd (fitFst hf)
  have hshape := fitFst (fitSnd (fitSnd he))
  have hp := fitFst (fitSnd he)
  have hsamp := fitFst (fitSnd (fitSnd (fitSnd (fitSnd he))))
  have hlen := (list_iff _ _).mp (fitFst (fitFst hf)) |>.1
  have hlens := (list_iff _ _).mp (fitFst (fitSnd (fitFst he))) |>.1
  have hh := (nat_iff _ _).mp (fitFst (fitSnd (fitSnd hshape)))
  have hbis := (nat_iff _ _).mp
    (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd hp))))))))
  have hH := (nat_iff _ _).mp (fitSnd (fitSnd hsamp))
  have hCM : inputMetric x+1 ≤ M := by unfold M; omega
  change x.1.1.length ≤ inputMetric x at hlen
  change x.1.2.1.2.1.length ≤ inputMetric x at hlens
  change x.1.2.2.2.1.2.2.1 ≤ inputMetric x at hh
  change x.1.2.2.1.2.2.2.2.2.2.2.2 ≤ inputMetric x at hbis
  change x.1.2.2.2.2.2.1.2.2 ≤ inputMetric x at hH
  have hm : x.1.1.length/2 ≤ M := (Nat.div_le_self _ _).trans
    (hlen.trans (by omega))
  have hsup : supportCap x.1.2.1 ≤ M := (supportCap_le_length _).trans
    (hlens.trans (by omega))
  have hheight : x.1.2.2.2.1.2.2.1+1 ≤ M := (Nat.add_le_add_right hh 1).trans hCM
  have hheight' : x.1.2.2.2.1.2.2.1 ≤ M := (Nat.le_succ _).trans hheight
  have hH' : x.1.2.2.2.2.2.1.2.2 ≤ M := hH.trans (by omega)
  have hbis' : x.1.2.2.1.2.2.2.2.2.2.2.2+1 ≤ M := (Nat.add_le_add_right hbis 1).trans hCM
  have hb : trialBits x ≤ M := by
    unfold trialBits M
    have := Nat.log2_le_self (trialCoordinateCap x)
    omega
  unfold flatTrialWork trialFee
  dsimp only
  calc
    _ ≤ M*(M*(12*M+93+4*M)+M*(12*M+31)+14*M+152+6*M+2*M+2*M+4)+5 := by gcongr
    _ ≤ 400*M^3 := by
      have hm2 : M ≤ M^2 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ M) (show 1 ≤ 2 by decide)
      have hm3 : M^2 ≤ M^3 := Nat.pow_le_pow_right (by omega : 1 ≤ M) (by decide)
      nlinarith

end Engine.FixedGrid.Storage
