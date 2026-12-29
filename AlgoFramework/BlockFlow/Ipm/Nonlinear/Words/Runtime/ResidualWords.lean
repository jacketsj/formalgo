import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualProvider
import Engine.FixedGridRatioLoopPlan
import Engine.Tabulate
import MachineKit.SumGrowth
import MachineKit.VerifiedWord
import Engine.FixedGridLiveBounds
import Engine.WordMetricRows

/-! # Executable final price residual scan

Every row reads one cached column, evaluates the existing dyadic
regularizer on its signed price, and converts the squared-grid
numerator by a charged stackless quotient. The result array is
allocated once and filled at the original column addresses. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Residual
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

abbrev Input := PriceTable × Nat × Mutable
abbrev RowInput := Input × Nat

def args (x : RowInput) : Residual.PriceInput := x.1.1.residualInput x.1.2.1 x.1.2.2 x.2

def cell (x : Input) (j : Nat) : Parts := x.1.residual x.2.1 x.2.2 j

def rawPlan : Algorithm (fun x : Residual.PriceInput => (x.1,priceRaw x)) :=
  ((Dyadic.forwardPlan.first Residual.PriceInput).prepare (fun x : Residual.PriceInput =>
    ((x.1,x.2.2.2.1),x))).map (fun z => (z.2.1,priceWithH z.2 z.1))

def downPlan : Algorithm (fun x : Nat × Parts => downGrid x.1 x.2) :=
  (ofRatioLoopPlan.prepare (fun x : Nat × Parts => (1,x.2,x.1))).congr
    (fun x => by simp [ofRatio,Engine.FixedGrid.scale,downGrid])

def rowPlan : Algorithm (fun x : RowInput => cell x.1 x.2) :=
  ((rawPlan.prepare args).thenDo downPlan).congr (fun _ => rfl)

def rowWork (x : RowInput) : Nat :=
  4*Dyadic.level (args x).1 (absNumerator (args x).2.2.2.1)+
    4*(absNumerator (priceRaw (args x))).log2+21

set_option maxHeartbeats 2000000 in
theorem row_cost (x : RowInput) : rowPlan.cost x ≤ rowWork x := by
  let a := args x
  have h := ofRatioLoopPlan_cost (1,priceRaw a,a.1)
  rw [show ofRatioWork (1,priceRaw a,a.1)=4*(absNumerator (priceRaw a)).log2+8 by
    simp [ofRatioWork,ratioDividend,absNumerator]] at h
  change 1+(1+Dyadic.forwardPlan.cost (a.1,a.2.2.2.1)+1)+
    (1+ofRatioLoopPlan.cost (1,priceRaw a,a.1)) ≤ _
  rw [Dyadic.forwardPlan_cost]
  change 1+(1+(4*Dyadic.level a.1 (absNumerator a.2.2.2.1)+9)+1)+
    (1+ofRatioLoopPlan.cost (1,priceRaw a,a.1)) ≤
      4*Dyadic.level a.1 (absNumerator a.2.2.2.1)+4*(absNumerator (priceRaw a)).log2+21
  omega

def count (x : Input) : Nat := x.1.2.2.length

def output (x : Input) : List Parts := x.1.residuals x.2.1 x.2.2

def plan : Algorithm output := Algorithm.tabulate count cell rowPlan

def retainedPlan : Algorithm (fun x : Input => (x,output x)) := Algorithm.appendEntries count cell rowPlan

def work (x : Input) : Nat := ((List.range (count x)).map (fun j => rowWork (x,j)+5)).sum+count x+5

theorem batch_cost (x : Input) : plan.cost x ≤ work x := by
  change ((List.range (count x)).map (fun j => rowPlan.cost (x,j)+5)).sum+count x+5 ≤ _
  unfold work
  have hsum (xs : List Nat) : (xs.map (fun j => rowPlan.cost (x,j)+5)).sum ≤
      (xs.map (fun j => rowWork (x,j)+5)).sum := by
    induction xs with
    | nil => simp
    | cons j xs ih => simpa only [List.map_cons,List.sum_cons] using
        Nat.add_le_add (Nat.add_le_add_right (row_cost (x,j)) 5) ih
  exact Nat.add_le_add_right (Nat.add_le_add_right (hsum _) _) _

/-- A uniform logarithmic charge follows from bounded normalized
scale, price and squared residual numerator, on each actual row. -/
theorem work_bits (x : Input) (B W : Nat)
    (hlevel : ∀ j<count x, Dyadic.level (args (x,j)).1 (absNumerator (args (x,j)).2.2.2.1) ≤ B)
    (hraw : ∀ j<count x, absNumerator (priceRaw (args (x,j))) ≤ 2^W) :
    work x ≤ count x*(4*B+4*W+27)+5 := by
  have hrow (j : Nat) (hj : j<count x) : rowWork (x,j)+5 ≤ 4*B+4*W+26 := by
    have hl := Nat.log_mono_right (b:=2) (hraw j hj)
    rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hl
    unfold rowWork
    have hd := hlevel j hj
    omega
  have hsum (xs : List Nat) (h : ∀ j∈xs, j<count x) :
      (xs.map (fun j => rowWork (x,j)+5)).sum ≤ xs.length*(4*B+4*W+26) := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      have hj := hrow j (h j (by simp))
      have hs := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add hj hs).trans_eq (by ring)
  have h := hsum (List.range (count x)) (fun _ => List.mem_range.mp)
  rw [List.length_range] at h
  unfold work
  rw [show 4*B+4*W+27 = (4*B+4*W+26)+1 by omega,Nat.mul_add,Nat.mul_one]
  omega

theorem batch_cost_bits (x : Input) (B W : Nat)
    (hlevel : ∀ j<count x, Dyadic.level (args (x,j)).1 (absNumerator (args (x,j)).2.2.2.1) ≤ B)
    (hraw : ∀ j<count x, absNumerator (priceRaw (args (x,j))) ≤ 2^W) :
    plan.cost x ≤ count x*(4*B+4*W+27)+5 := (batch_cost x).trans (work_bits x B W hlevel hraw)

-- All raw inputs, including malformed arrays, have polynomial
-- scalar intermediates. This bound is for compilation; the tight
-- represented source charge is the logarithmic bound above.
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
private theorem fit_args (x : RowInput) : Fits (inputMetric x) (args x) := by
  have h := fit_fst (fits_metric x)
  have hp := fit_fst h
  have hn := fit_fst (fit_snd h)
  have hz := fit_snd (fit_snd h)
  have hcol := fit_read (fit_snd (fit_snd hp))
    (by change Fits (inputMetric x) (((0,0),0) : Storage.Column); exact prod (prod (nat (Nat.zero_le _)) (nat (Nat.zero_le _))) (nat (Nat.zero_le _))) x.2
  have hw := fit_read (fit_fst (fit_snd (fit_fst hz)))
    (by change Fits (inputMetric x) (((0,0),((0,0),0)) : ColumnState);
        exact prod (prod (nat (Nat.zero_le _)) (nat (Nat.zero_le _)))
          (prod (prod (nat (Nat.zero_le _)) (nat (Nat.zero_le _))) (nat (Nat.zero_le _)))) x.2
  exact prod hn (prod (fit_fst (fit_snd hp)) (prod (fit_fst hcol)
    (prod (fit_fst hw) (prod (fit_fst (fit_snd hw)) (nat (Nat.zero_le _))))))

open Engine.WordMetric in
private theorem fit_magnitude {M : Nat} {p : Parts} (hp : Fits M p) : magnitude p ≤ 2*M := by
  have h₁ := (nat_iff _ _).mp (fit_fst hp)
  have h₂ := (nat_iff _ _).mp (fit_snd hp)
  unfold magnitude
  omega

open Engine.WordMetric in
private theorem scalar_bounds (a : Residual.PriceInput) (M : Nat) (h : Fits M a) :
    Dyadic.level a.1 (absNumerator a.2.2.2.1) ≤ 3*M ∧
    absNumerator (priceRaw a) ≤ 12*(M+1)^3 := by
  let v := a.2.2.2.1
  let g := a.2.2.1
  let μ := a.2.1
  let dot := a.2.2.2.2.1
  let n := a.1
  have hn : n≤M := (nat_iff _ _).mp (fit_fst h)
  have hmu : magnitude μ≤2*M := fit_magnitude (fit_fst (fit_snd h))
  have hg : magnitude g≤2*M := fit_magnitude (fit_fst (fit_snd (fit_snd h)))
  have hv : magnitude v≤2*M := fit_magnitude (fit_fst (fit_snd (fit_snd (fit_snd h))))
  have hd : magnitude dot≤2*M := fit_magnitude (fit_fst (fit_snd (fit_snd (fit_snd (fit_snd h)))))
  have hv' : absNumerator v ≤ 2*M := (normalize_magnitude v).trans hv
  have hL : Dyadic.level n (absNumerator v) ≤ 3*M := by
    unfold Dyadic.level Library.ratioLength
    exact (Nat.log2_le_self _).trans ((Nat.div_le_self _ _).trans (by omega))
  refine ⟨hL,?_⟩
  have hf : magnitude (Dyadic.forward n v)≤3*M+3*M*M := by
    unfold Dyadic.forward Dyadic.forwardMagnitude
    rw [Dyadic.signed_magnitude]
    apply (Nat.sub_le _ _).trans
    exact Nat.add_le_add ((Nat.div_le_self _ _).trans (by change absNumerator v+n≤_; omega))
      (Nat.mul_le_mul hL hn)
  have hm : magnitude (priceRaw a) ≤ n*magnitude g+magnitude dot+magnitude μ*magnitude (Dyadic.forward n v) := by
    unfold priceRaw priceWithH
    have h1 := add_magnitude (scale n g) dot
    have h2 := add_magnitude (add (scale n g) dot) (rawMul μ (Dyadic.forward n v))
    rw [scale_magnitude] at h1
    have h3 := rawMul_magnitude μ (Dyadic.forward n v)
    exact h2.trans (Nat.add_le_add h1 h3)
  have hh := (normalize_magnitude (priceRaw a)).trans (hm.trans
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hn hg) hd) (Nat.mul_le_mul hmu hf)))
  change absNumerator (priceRaw a) ≤ _ at hh
  exact hh.trans (by nlinarith)

instance : Growth rowWork := by
  apply Growth.of_le (g := fun x : RowInput => 100*(inputMetric x+1)^3)
  intro x
  have h := scalar_bounds (args x) (inputMetric x) (fit_args x)
  have hl := (Nat.log2_le_self _).trans h.2
  unfold rowWork
  have hp : inputMetric x+1 ≤ (inputMetric x+1)^3 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < inputMetric x+1) (by decide : 1≤3)
  omega

instance : Growth count := by unfold count; exact Growth.projectedLength _
instance : Growth work := by
  letI : Growth (fun x : RowInput => rowWork x+5) := by infer_instance
  letI := Growth.rangeSum count (fun x j => rowWork (x,j)+5)
  unfold work
  infer_instance

-- Sketch: the retained tabulation charges the same per-entry work
-- plus one allocation and constant loop setup/exit.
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

set_option maxHeartbeats 4000000 in
-- Elaborate the allocated output and the nested local arithmetic.
noncomputable def region : VerifiedRegion (fun x : Input => (x,output x)) :=
  verified_bounded(retainedPlan,work,retained_cost)

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Input × List Parts) => y=(x,output x)⟩ (fun x => C*total work x) := region.word
#machine_check word

end BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualWords
