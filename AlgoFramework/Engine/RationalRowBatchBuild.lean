import Engine.RationalRowBatchWord

/-! Allocate the result table once, then execute a shared retained
rational row traversal. The machine-growth proof is uniform over
row views whose length is bounded by the input metric. Its exposed
work still records every actual row length. -/

namespace Engine.RationalWords.RowBatch
open MachineKit.Control Formalgo.Lib.IR

variable {P R V : Type} [Inhabited R]
variable (size : V → Nat) (term : V → Nat → Nat × Words)
variable (view : P → R → V) (restore : V → P) (post : R → Words → Service.Query)

def allocated (x : Env P R) : Input P R :=
  (x, List.replicate x.2.2.1 (default : IndexFold.Acc))
def build (x : Env P R) : Input P R := output size term view post (allocated x)
def buildWork (x : Env P R) : Nat := x.2.2.1 + 1 + work size view (allocated x)

def buildPlan : Algorithm (build size term view post) :=
  allocatePlan.thenDo ⟨controller size term view post, work size view, solves size term view post⟩

theorem buildSolves : (buildPlan size term view post).kernel.Solves
    (fun x y => y = build size term view post x) (buildWork size view) :=
  (buildPlan size term view post).correct

theorem volume_le (x : Input P R) (M : Nat)
    (h : ∀ i, size (view x.1.2.1 (header x.1 i)) ≤ M) :
    volume size view x ≤ x.1.2.2.1 * M := by
  have aux (is : List Nat) :
      (is.map (fun i => size (view x.1.2.1 (header x.1 i)))).sum ≤ is.length * M := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have hi := h i
      omega
  unfold volume
  simpa only [List.length_range] using aux (List.range x.1.2.2.1)

variable [Formalgo.Code P Nat] [Formalgo.Code R Nat]

/-- Coarse polynomial for the word-size selector, independent of the
actual accumulator values and robust to out-of-range header reads. -/
theorem buildGrowth (hsize : ∀ x : Env P R, ∀ i, size (view x.2.1 (header x i)) ≤ inputMetric x) :
    Growth (buildWork size view) := by
  refine ⟨⟨256, 3, fun x => ?_⟩⟩
  let T := inputMetric x + 2
  have hT : 2 ≤ T := by unfold T; omega
  have hx := (WordMetric.prod_iff (inputMetric x) x.1 x.2).mp (WordMetric.fits_metric x)
  have hcap := (WordMetric.nat_iff _ _).mp hx.1
  have hy := (WordMetric.prod_iff (inputMetric x) x.2.1 x.2.2).mp hx.2
  have hr := (WordMetric.prod_iff (inputMetric x) x.2.2.1 x.2.2.2).mp hy.2
  have hc := (WordMetric.nat_iff _ _).mp hr.1
  have hc' : x.2.2.1 ≤ T := by unfold T; omega
  have hmax : Guard.cap x.1 ≤ T := by unfold Guard.cap T; omega
  have hlog := (Nat.log2_le_self (Guard.cap x.1)).trans hmax
  have hfee : Guard.work (x.1,0,zero,zero)+8 ≤ 100*T := by
    change 24*((Guard.cap x.1).log2+1)+71+8 ≤ _
    omega
  have hv := (volume_le size view (allocated x) T
    (fun i => (hsize x i).trans (by unfold T; omega))).trans (Nat.mul_le_mul_right T hc')
  have hpow : T^2 ≤ T^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow1 : T ≤ T^3 := by simpa using Nat.pow_le_pow_right (show 1 ≤ T by omega) (by decide : 1≤3)
  have hpow0 : 1 ≤ T^3 := Nat.pow_pos (by omega)
  rw [buildWork,work_eq]
  change x.2.2.1 + 1 + (volume size view (allocated x) *
    (Guard.work (x.1,0,zero,zero)+4) + x.2.2.1 * (Guard.work (x.1,0,zero,zero)+8) + 3) ≤ 256*T^3
  calc
    _ ≤ T+1+(T*T*(100*T)+T*(100*T)+3) := by
      have hfee' : Guard.work (x.1,0,zero,zero)+4 ≤ 100*T := by omega
      gcongr
    _ ≤ _ := by nlinarith

variable [Layout P] [Layout R] [Layout (List R)] [Layout V]

noncomputable def buildTree (hrestore : ∀ p r, restore (view p r) = p) :
    InvariantProgram (buildPlan size term view post).kernel :=
  .thenDo (.infer _) (tree size term view restore post hrestore)

end Engine.RationalWords.RowBatch
