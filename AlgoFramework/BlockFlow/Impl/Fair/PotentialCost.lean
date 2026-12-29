import BlockFlow.Impl.Fair.PotentialPlan

/-!
# Public charge of sparse potential evaluation

The length of the coefficient table cannot affect the number of
membership records. An empty value column therefore gives the same
row bill and permits the growth proof to use only original fields.
-/

namespace BlockFlow.Impl.Fair.PotentialWords

open Engine Engine.RationalWords MachineKit.Control Formalgo Formalgo.Lib.IR

def shape (x : Input) : SegmentSums.Env :=
  (x.1.1,([],x.2.1),x.2.2)

def work (x : Input) :=
  CoeffRows.work x.1 + (x.1.2.2.1 + 1 + (2 * x.1.2.2.1 + 3)) +
    (1 + SegmentSums.work (shape x))

-- Sketch: Both scalar prices depend on the cap. All row lengths
-- depend on the transpose alone.
theorem plan_cost (x : Input) : plan.cost x = work x := by
  let z := (CoeffRows.build x.1,x.2)
  change CoeffRows.work x.1 + (length z + 1 + (2 * length z + 3)) +
    (1 + SegmentSums.work (second (z,(List.range (length z)).map (cell z)))) = _
  rfl

-- Sketch: The empty list costs one length word, already paid for
-- by the scalar after the cap in the original encoding.
theorem shape_metric (x : Input) : inputMetric (shape x) ≤ inputMetric x := by
  have hx := (WordMetric.prod_iff _ x.1 x.2).mp (WordMetric.fits_metric x)
  obtain ⟨hc,_⟩ := (WordMetric.prod_iff _ x.1.1 x.1.2).mp hx.1
  obtain ⟨hi,ht⟩ := (WordMetric.prod_iff _ x.2.1 x.2.2).mp hx.2
  apply WordMetric.metric_le
  · exact WordMetric.prod hc (WordMetric.prod
      (WordMetric.prod (WordMetric.list (Nat.zero_le _) (by simp)) hi) ht)
  · refine le_trans ?_ (length_le_inputMetric x)
    change ([x.1.1] ++ (([0] ++ Code.encode (Value := Nat) x.2.1) ++
      Code.encode (Value := Nat) x.2.2)).length ≤
      (([x.1.1] ++ ([x.1.2.1] ++ Code.encode (Value := Nat) x.1.2.2)) ++
      (Code.encode (Value := Nat) x.2.1 ++ Code.encode (Value := Nat) x.2.2)).length
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

attribute [charge_atom] work
instance : Growth work := by
  haveI : Growth (fun x : Input => SegmentSums.work (shape x)) :=
    Growth.comp _ shape shape_metric
  haveI : Growth (fun x : Input => CoeffRows.work x.1) := Growth.fst _
  unfold work
  infer_instance

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound fun x => (plan_cost x).le

end BlockFlow.Impl.Fair.PotentialWords
