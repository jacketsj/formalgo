import BlockFlow.Ipm.Nonlinear.Words.Runtime.PrimalResidual
import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualWords

/-! # Executable sparse primal residual scan
Each coordinate reads the supplied ordinary-grid cost estimate and
accumulates its own clipped sparse row directly from the retained
matrix and price arrays. The scalar regularizer and final signed
grid quotient use the same routines as the price residual scan. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.PrimalWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Residual
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

abbrev Input := PrimalTable × Nat × Parts × Mutable × List Parts
abbrev RowCall := Input × Nat
abbrev Context := Nat × Parts × Parts × Parts

def rowArgs (x : RowCall) : Residual.RowInput := x.1.1.rowInput x.1.2.2.2.1 x.2

def context (x : RowCall) : Context :=
  (x.1.2.1,x.1.2.2.1,Storage.read x.1.2.2.2.2 x.2,Storage.read x.1.2.2.2.1.1.1 x.2)

def rawAt (x : RowCall) : Parts :=
  let c := context x
  primalRawEstimate c.1 c.2.1 c.2.2.1 c.2.2.2 (rowDot (rowArgs x))

def cell (x : Input) (i : Nat) : Parts := x.1.residual x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 i

def withH (x : Parts × Context) (h : Parts) : Nat × Parts :=
  (x.2.1,add (sub (scale x.2.1 x.2.2.2.1) x.1) (rawMul x.2.2.1 h))

def scalarRaw (x : Parts × Context) : Nat × Parts :=
  withH x (Dyadic.forward x.2.1 x.2.2.2.2)

def dotPlan : Algorithm (fun x : RowCall => (rowDot (rowArgs x),context x)) :=
  (rowDotPlan.first Context).prepare (fun x : RowCall => (rowArgs x,context x))

def rawPlan : Algorithm scalarRaw :=
  ((Dyadic.forwardPlan.first (Parts × Context)).prepare
    (fun x : Parts × Context => ((x.2.1,x.2.2.2.2),x))).map (fun z => withH z.2 z.1)

def rowPlan : Algorithm (fun x : RowCall => cell x.1 x.2) :=
  ((dotPlan.thenDo rawPlan).thenDo ResidualWords.downPlan).congr (fun _ => rfl)

def rowLength (x : RowCall) : Nat := (rowArgs x).2.2.2

def rowLevel (x : RowCall) : Nat := Dyadic.level (context x).1 (absNumerator (context x).2.2.2)

def rowWork (x : RowCall) : Nat := 2*rowLength x+4*rowLevel x+4*(absNumerator (rawAt x)).log2+26

set_option maxHeartbeats 2000000 in
theorem row_cost (x : RowCall) : rowPlan.cost x ≤ rowWork x := by
  have h := ofRatioLoopPlan_cost (1,rawAt x,(context x).1)
  rw [show ofRatioWork (1,rawAt x,(context x).1)=4*(absNumerator (rawAt x)).log2+8 by
    simp [ofRatioWork,ratioDividend,absNumerator]] at h
  change (1+rowDotPlan.cost (rowArgs x)+(1+Dyadic.forwardPlan.cost ((context x).1,(context x).2.2.2)+1))+
    (1+ofRatioLoopPlan.cost (1,rawAt x,(context x).1))≤_
  rw [rowDotPlan_cost,Dyadic.forwardPlan_cost]
  change 1+(2*rowLength x+5)+(1+(4*rowLevel x+9)+1)+(1+ofRatioLoopPlan.cost (1,rawAt x,(context x).1)) ≤ _
  unfold rowWork
  omega

def count (x : Input) : Nat := x.1.1.length

def output (x : Input) : List Parts := x.1.residuals x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def retainedPlan : Algorithm (fun x : Input => (x,output x)) := Algorithm.appendEntries count cell rowPlan

def work (x : Input) : Nat := ((List.range (count x)).map (fun j => rowWork (x,j)+5)).sum+count x+5

def volume (x : Input) : Nat := ((List.range (count x)).map (fun j => rowLength (x,j))).sum

-- Charge the actual entries visited, including repetitions if the
-- descriptor intervals overlap, plus bounded local scalar arithmetic.
theorem work_bits (x : Input) (B W : Nat)
    (hlevel : ∀ j<count x, rowLevel (x,j) ≤ B)
    (hraw : ∀ j<count x, absNumerator (rawAt (x,j)) ≤ 2^W) :
    work x ≤ 2*volume x+count x*(4*B+4*W+32)+5 := by
  have hrow (j : Nat) (hj : j<count x) : rowWork (x,j)+5 ≤
      2*rowLength (x,j)+(4*B+4*W+31) := by
    have hl := Nat.log_mono_right (b:=2) (hraw j hj)
    rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hl
    unfold rowWork
    have hd := hlevel j hj
    omega
  have hsum (xs : List Nat) (h : ∀ j∈xs, j<count x) :
      (xs.map (fun j => rowWork (x,j)+5)).sum ≤
        2*(xs.map (fun j => rowLength (x,j))).sum+xs.length*(4*B+4*W+31) := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      have hj := hrow j (h j (by simp))
      have hs := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add hj hs).trans_eq (by ring)
  have h := hsum (List.range (count x)) (fun _ => List.mem_range.mp)
  rw [List.length_range] at h
  unfold work volume
  rw [show 4*B+4*W+32 = (4*B+4*W+31)+1 by omega,Nat.mul_add,Nat.mul_one]
  omega

theorem retained_cost (x : Input) : retainedPlan.cost x ≤ work x := by
  change count x+1+(((List.range (count x)).map (fun j => 1+rowPlan.cost (x,j)+1+3)).sum+3) ≤ _
  simp_rw [show ∀ j : Nat, 1+rowPlan.cost (x,j)+1+3=rowPlan.cost (x,j)+5 from fun _ => by omega]
  have hsum (xs : List Nat) : (xs.map (fun j => rowPlan.cost (x,j)+5)).sum ≤
      (xs.map (fun j => rowWork (x,j)+5)).sum := by
    induction xs with
    | nil => simp
    | cons j xs ih => simpa only [List.map_cons,List.sum_cons] using
        Nat.add_le_add (Nat.add_le_add_right (row_cost (x,j)) 5) ih
  unfold work
  have h := hsum (List.range (count x))
  omega

open Engine.WordMetric in
private theorem fit_fst {A B : Type} [Code A Nat] [Code B Nat]
    {M : Nat} {a : A} {b : B} (h : Fits M (a,b)) : Fits M a := (prod_iff _ _ _).mp h |>.1
open Engine.WordMetric in
private theorem fit_snd {A B : Type} [Code A Nat] [Code B Nat]
    {M : Nat} {a : A} {b : B} (h : Fits M (a,b)) : Fits M b := (prod_iff _ _ _).mp h |>.2
open Engine.WordMetric in
private theorem fit_read {A : Type} [Inhabited A] [Code A Nat] {M : Nat} {xs : List A}
    (h : Fits M xs) (hdefault : Fits M (default:A)) (i : Nat) : Fits M (Coordinates.read xs i) := by
  by_cases hi : i<xs.length
  · simp only [Coordinates.read,List.getElem?_eq_getElem hi,Option.getD_some]
    exact (list_iff _ _).mp h |>.2 _ (List.getElem_mem hi)
  · rw [Coordinates.read,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none]
    exact hdefault
open Engine.WordMetric in
private theorem fit_magnitude {M : Nat} {p : Parts} (hp : Fits M p) : magnitude p ≤ 2*M := by
  have h₁ := (nat_iff _ _).mp (fit_fst hp)
  have h₂ := (nat_iff _ _).mp (fit_snd hp)
  unfold magnitude
  omega

open Engine.WordMetric in
private theorem dot_bound (x : Residual.RowInput) (M : Nat)
    (he : Fits M x.1) (hv : Fits M x.2.1) (hlen : x.2.2.2≤M) :
    magnitude (rowDot x) ≤ 4*M^3 := by
  have ht (i : Nat) : magnitude (dotTerm x i) ≤ 4*M^2 := by
    let e := Storage.read x.1 (x.2.2.1+i)
    have hE : Fits M e := fit_read he (by
      change Fits M ((0,(0,0)) : Entry)
      exact prod (nat (Nat.zero_le _)) (prod (nat (Nat.zero_le _)) (nat (Nat.zero_le _)))) _
    have hV := fit_read hv (by
      change Fits M (((0,0),((0,0),0)) : ColumnState)
      exact prod (prod (nat (Nat.zero_le _)) (nat (Nat.zero_le _)))
        (prod (prod (nat (Nat.zero_le _)) (nat (Nat.zero_le _))) (nat (Nat.zero_le _)))) e.1
    have h := (rawMul_magnitude e.2 (Storage.read x.2.1 e.1).1).trans
      (Nat.mul_le_mul (fit_magnitude (fit_snd hE)) (fit_magnitude (fit_fst hV)))
    change magnitude (dotTerm x i)≤_ at h
    exact h.trans_eq (by ring)
  have hfold (is : List Nat) (p : Parts) :
      magnitude (is.foldl (dotStep x) p)≤ magnitude p+is.length*(4*M^2) := by
    induction is generalizing p with
    | nil => simp
    | cons i is ih =>
      rw [List.foldl_cons]
      refine (ih (dotStep x p i)).trans ?_
      have h := (add_magnitude p (dotTerm x i)).trans (Nat.add_le_add_left (ht i) _)
      change magnitude (dotStep x p i)≤_ at h
      simp only [List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add_right h _).trans_eq (by ring)
  unfold rowDot
  refine (hfold _ _).trans ?_
  rw [List.length_range,show magnitude (0,0)=0 by rfl,zero_add]
  exact (Nat.mul_le_mul_right _ hlen).trans_eq (by ring)

open Engine.WordMetric in
private theorem all_bounds (x : RowCall) :
    let M := inputMetric x
    rowLength x≤M ∧ rowLevel x≤3*M ∧ absNumerator (rawAt x)≤20*(M+1)^3 := by
  dsimp only
  let M := inputMetric x
  have h := fit_fst (fits_metric x)
  have hP := fit_fst h
  have hE := fit_snd hP
  have hn := (nat_iff _ _).mp (fit_fst (fit_snd h))
  have hMu := fit_magnitude (fit_fst (fit_snd (fit_snd h)))
  have hz := fit_fst (fit_snd (fit_snd (fit_snd h)))
  have hV := fit_fst (fit_snd (fit_fst hz))
  have hF := fit_magnitude (fit_read (fit_snd (fit_snd (fit_snd (fit_snd h))))
    (by change Fits M ((0,0) : Parts); exact prod (nat (Nat.zero_le _)) (nat (Nat.zero_le _))) x.2)
  have hR := fit_magnitude (fit_read (fit_fst (fit_fst hz))
    (by change Fits M ((0,0) : Parts); exact prod (nat (Nat.zero_le _)) (nat (Nat.zero_le _))) x.2)
  have hlen : rowLength x≤M := by
    unfold rowLength rowArgs PrimalTable.rowInput PrimalTable.row
    dsimp only
    exact (Nat.min_le_right _ _).trans ((Nat.sub_le _ _).trans ((list_iff _ _).mp hE).1)
  have hd := dot_bound (rowArgs x) M hE hV hlen
  let c := context x
  have hn' : c.1≤M := hn
  have hμ : magnitude c.2.1≤2*M := hMu
  have hf : magnitude c.2.2.1≤2*M := hF
  have hr : magnitude c.2.2.2≤2*M := hR
  have hr' : absNumerator c.2.2.2≤2*M := (normalize_magnitude _).trans hr
  have hL : rowLevel x≤3*M := by
    unfold rowLevel Dyadic.level Library.ratioLength
    change ((absNumerator c.2.2.2+c.1)/c.1).log2≤3*M
    exact (Nat.log2_le_self _).trans ((Nat.div_le_self _ _).trans (by omega))
  refine ⟨hlen,hL,?_⟩
  have hH : magnitude (Dyadic.forward c.1 c.2.2.2)≤3*M+3*M*M := by
    unfold Dyadic.forward Dyadic.forwardMagnitude
    rw [Dyadic.signed_magnitude]
    apply (Nat.sub_le _ _).trans
    exact Nat.add_le_add ((Nat.div_le_self _ _).trans (by change absNumerator c.2.2.2+c.1≤_; omega))
      (Nat.mul_le_mul (show Dyadic.level c.1 (absNumerator c.2.2.2)≤_ from hL) hn')
  have hraw : magnitude (rawAt x)≤c.1*magnitude c.2.2.1+magnitude (rowDot (rowArgs x))+
      magnitude c.2.1*magnitude (Dyadic.forward c.1 c.2.2.2) := by
    unfold rawAt primalRawEstimate
    change magnitude (add (sub (scale c.1 c.2.2.1) (rowDot (rowArgs x)))
      (rawMul c.2.1 (Dyadic.forward c.1 c.2.2.2)))≤_
    have h1 := sub_magnitude (scale c.1 c.2.2.1) (rowDot (rowArgs x))
    rw [scale_magnitude] at h1
    exact (add_magnitude _ _).trans (Nat.add_le_add h1 (rawMul_magnitude _ _))
  have hh := (normalize_magnitude (rawAt x)).trans (hraw.trans
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hn' hf) hd) (Nat.mul_le_mul hμ hH)))
  change absNumerator (rawAt x)≤_ at hh
  exact hh.trans (by nlinarith)

instance : Growth rowWork := by
  apply Growth.of_le (g := fun x : RowCall => 120*(inputMetric x+1)^3)
  intro x
  obtain ⟨hlen,hlevel,hraw⟩ := all_bounds x
  have hl := (Nat.log2_le_self _).trans hraw
  unfold rowWork
  have hp : inputMetric x+1 ≤ (inputMetric x+1)^3 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < inputMetric x+1) (by decide : 1≤3)
  omega

instance : Growth count := by unfold count; exact Growth.projectedLength _
instance : Growth work := by
  letI : Growth (fun x : RowCall => rowWork x+5) := by infer_instance
  letI := Growth.rangeSum count (fun x j => rowWork (x,j)+5)
  unfold work
  infer_instance

set_option maxHeartbeats 4000000 in
-- The outer output allocation retains the input while the local
-- row fold reads the original sparse entry and column arrays.
noncomputable def region : VerifiedRegion (fun x : Input => (x,output x)) :=
  verified_bounded(retainedPlan,work,retained_cost)

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Input × List Parts) => y=(x,output x)⟩ (fun x => C*total work x) := region.word
#machine_check word

end BlockFlow.Ipm.Nonlinear.Words.Runtime.PrimalWords
