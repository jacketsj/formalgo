import BlockFlow.Impl.Finite.StageWords.Controller.BuilderRowMachine
import Engine.WordMetric

/-! Account for the actual raw fraction normalization of each
physical builder row. Indexed reads inherit the stored word
bound, so every GCD call has a logarithmic operand allowance. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.BuilderRows
open Engine Engine.Library Engine.RationalWords Engine.FixedGrid MachineKit.Control Formalgo Formalgo.Lib.IR

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem projectedFits {A B : Type} [Code A ℕ] [Code B ℕ]
    (f : A→B) [h : Growth.MetricPath f] (x : A) {w : ℕ} (hx : inputMetric x ≤ 2^w) :
    WordMetric.Fits (2^w) (f x) :=
  fun _ hz=>(le_inputMetric _ hz).trans ((h.le x).trans hx)

-- Sketch: A valid index reads a stored row, otherwise the
-- actual total array lookup supplies its bounded default.
private theorem readFits {A : Type} [Code A ℕ] [Inhabited A] (xs : List A) (i B : ℕ)
    (hx : WordMetric.Fits B xs) (hd : WordMetric.Fits B (default : A)) :
    WordMetric.Fits B (Coordinates.read xs i) := by
  by_cases hi : i<xs.length
  · rw [Coordinates.read,List.getElem?_eq_getElem hi,Option.getD_some]
    exact (WordMetric.list_iff _ _).mp hx |>.2 _ (List.getElem_mem hi)
  · rw [Coordinates.read,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none]
    exact hd

private theorem natDefault (B : ℕ) : WordMetric.Fits B (default : ℕ) := WordMetric.nat (Nat.zero_le _)
private theorem pairDefault (B : ℕ) : WordMetric.Fits B (default : ℕ×ℕ) := WordMetric.prod (natDefault _) (natDefault _)

/-- Per local normalized rational word allowance. A pair of
signed numerator parts can require one extra sum bit. -/
def reductionFee (w : ℕ) := 12*(w+1)+23

-- Sketch: The two signed numerator parts are each bounded
-- by the input power, and their sum fits one additional bit.
theorem reduceBound (x : Raw) (w : ℕ) (h : WordMetric.Fits (2^w) x) :
    reduceWork x ≤ reductionFee w := by
  obtain ⟨hnum,hden⟩ := (WordMetric.prod_iff _ _ _).mp h
  obtain ⟨hp,hn⟩ := (WordMetric.prod_iff _ _ _).mp hnum
  have hp' := (WordMetric.nat_iff _ _).mp hp
  have hn' := (WordMetric.nat_iff _ _).mp hn
  have hd := (WordMetric.nat_iff _ _).mp hden
  apply reduceWork_le_bits (w:=w+1)
  constructor
  · change x.1.1+x.1.2 ≤ 2^(w+1)
    calc
      _ ≤ 2^w+2^w := Nat.add_le_add hp' hn'
      _ = _ := by rw [pow_succ]; omega
  · exact hd.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

private theorem primal_fits (x : Input) (i w : ℕ) (hx : inputMetric x ≤ 2^w) :
    WordMetric.Fits (2^w) (primal x i) := by
  apply WordMetric.prod
  · exact WordMetric.prod (readFits _ _ _ (projectedFits (fun z : Input=>z.2.2.1.1) x hx) (natDefault _)) (WordMetric.nat (Nat.zero_le _))
  · exact projectedFits (fun z : Input=>z.1.2.2.1) x hx
private theorem price_fits (x : Input) (i w : ℕ) (hx : inputMetric x ≤ 2^w) :
    WordMetric.Fits (2^w) (price x i) := by
  exact WordMetric.prod
    (readFits _ _ _ (projectedFits (fun z : Input=>z.2.2.1.2) x hx) (pairDefault _))
    (projectedFits (fun z : Input=>z.1.2.2.1) x hx)
private theorem frac_fits (p : FractionWords) (B : ℕ) (h : WordMetric.Fits B p) :
    WordMetric.Fits B (frac p) := by
  obtain ⟨hn,hd⟩ := (WordMetric.prod_iff _ _ _).mp h
  exact WordMetric.prod (WordMetric.prod hn (WordMetric.nat (Nat.zero_le _))) hd
private theorem flow_fits (x : Input) (i w : ℕ) (hx : inputMetric x ≤ 2^w) :
    WordMetric.Fits (2^w) (flowPenalty x i) :=
  frac_fits _ _ (readFits _ _ _ (projectedFits (fun z : Input=>z.2.2.2.2.1) x hx) (pairDefault _))
private theorem slack_fits (x : Input) (i w : ℕ) (hx : inputMetric x ≤ 2^w) :
    WordMetric.Fits (2^w) (slackPenalty x i) :=
  frac_fits _ _ (readFits _ _ _ (projectedFits (fun z : Input=>z.2.2.2.2.2) x hx) (pairDefault _))
private theorem demand_fits (x : Input) (i w : ℕ) (hx : inputMetric x ≤ 2^w) :
    WordMetric.Fits (2^w) ((Coordinates.read x.1.1.2.2.1 i,x.1.1.2.1):Raw) :=
  WordMetric.prod (readFits _ _ _ (projectedFits (fun z : Input=>z.1.1.2.2.1) x hx) (pairDefault _))
    (projectedFits (fun z : Input=>z.1.1.2.1) x hx)
private theorem cap_fits (x : Input) (i w : ℕ) (hx : inputMetric x ≤ 2^w) :
    WordMetric.Fits (2^w) ((Coordinates.read x.1.1.2.2.2.2.1 i,1):Raw) :=
  WordMetric.prod (readFits _ _ _ (projectedFits (fun z : Input=>z.1.1.2.2.2.2.1) x hx) (pairDefault _))
    (WordMetric.nat (Nat.one_le_pow _ _ (by decide)))
private theorem weight_fits (x : Input) (i w : ℕ) (hx : inputMetric x ≤ 2^w) :
    WordMetric.Fits (2^w) ((Coordinates.read x.1.1.2.2.2.2.2 i,1):Raw) :=
  WordMetric.prod (readFits _ _ _ (projectedFits (fun z : Input=>z.1.1.2.2.2.2.2) x hx) (pairDefault _))
    (WordMetric.nat (Nat.one_le_pow _ _ (by decide)))

-- Sketch: Each vertex call normalizes exactly two raw words.
theorem vertexFee_le (x : Input) (i w : ℕ) (hx : inputMetric x ≤ 2^w) :
    vertexKeepFee (x,i) ≤ 2*reductionFee w+2 := by
  have h₁ := reduceBound _ w (demand_fits x i w hx)
  have h₂ := reduceBound _ w (price_fits x i w hx)
  unfold vertexKeepFee vertexFee vertexRawFee rawVertex
  dsimp only
  omega

-- Sketch: An edge normalizes two primal values, capacity,
-- two penalties and one balance-cap price. The integer
-- geometry and constant coefficient are just retained fields.
theorem edgeFee_le (x : Input) (i w : ℕ) (hx : inputMetric x ≤ 2^w) :
    edgeKeepFee (x,i) ≤ 6*reductionFee w+7 := by
  have h₁ := reduceBound _ w (primal_fits x i w hx)
  have h₂ := reduceBound _ w (primal_fits x (Boundary.m x+i) w hx)
  have h₃ := reduceBound _ w (cap_fits x i w hx)
  have h₄ := reduceBound _ w (flow_fits x i w hx)
  have h₅ := reduceBound _ w (slack_fits x i w hx)
  have h₆ := reduceBound _ w (price_fits x (Boundary.n x+i) w hx)
  unfold edgeKeepFee edgeFee edgeRawFee rawEdge
  dsimp only
  omega

-- Sketch: The singleton group normalizes its load, load
-- price, fixed weight and flow penalty.
theorem groupFee_le (x : Input) (i w : ℕ) (hx : inputMetric x ≤ 2^w) :
    groupKeepFee (x,i) ≤ 4*reductionFee w+6 := by
  have h₁ := reduceBound _ w (primal_fits x (2*Boundary.m x+i) w hx)
  have h₂ := reduceBound _ w (price_fits x (Boundary.n x+Boundary.m x+i) w hx)
  have h₃ := reduceBound _ w (weight_fits x i w hx)
  have h₄ := reduceBound _ w (flow_fits x i w hx)
  unfold groupKeepFee groupFee groupRawFee rawGroup
  dsimp only
  omega

-- Sketch: Sum the local uniform fee over the actual allocated
-- row count. The explicit initial allocation contributes one
-- event per row and the fixed traversal framing remains.
private theorem tabulate_le {X R : Type} [Inhabited R] (entry : X→ℕ→R)
    (keep : Algorithm (fun z : X×ℕ=>(z,entry z.1 z.2))) (len : X→ℕ) (x : X) (B : ℕ)
    (h : ∀ i,keep.cost (x,i) ≤ B) :
    (OwnedTabulate.plan entry keep len).cost x ≤ len x*(B+5)+4 := by
  rw [OwnedTabulate.plan_cost]
  unfold OwnedTabulate.traverseWork
  have hs : ((List.range (len x)).map (fun i=>keep.cost (x,i)+4)).sum ≤
      len x*(B+4) := by
    calc
      _ ≤ ((List.range (len x)).map (fun _=>B+4)).sum := by
        apply List.sum_le_sum
        intro i hi
        exact Nat.add_le_add_right (h i) 4
      _ = _ := by simp [List.map_const',Nat.mul_comm]
  rw [Nat.mul_add] at hs ⊢
  omega

theorem vertexOwned_le (x : Input) (w : ℕ) (hx : inputMetric x ≤ 2^w) :
    vertexOwned.cost x ≤ Boundary.n x*(2*reductionFee w+7)+4 :=
  tabulate_le vertex vertexBounded Boundary.n x _ (fun i=>vertexFee_le x i w hx)
theorem edgeOwned_le (x : Input) (w : ℕ) (hx : inputMetric x ≤ 2^w) :
    edgeOwned.cost x ≤ Boundary.m x*(6*reductionFee w+12)+4 :=
  tabulate_le edge edgeBounded Boundary.m x _ (fun i=>edgeFee_le x i w hx)
theorem groupOwned_le (x : Input) (w : ℕ) (hx : inputMetric x ≤ 2^w) :
    groupOwned.cost x ≤ Boundary.m x*(4*reductionFee w+11)+4 :=
  tabulate_le group groupBounded Boundary.m x _ (fun i=>groupFee_le x i w hx)

end BlockFlow.Impl.Finite.Outer.StageWords.BuilderRows
