import Engine.RationalNormalizeBatch

/-! Normalize every cut and load column in a physical shared batch.
Cuts use scale one, loads scale four. A zero cut width produces the
total rational zero quotient; both denominator and final offset are
retained for the subsequent coefficient and solver stages. -/

namespace BlockFlow.Impl.BuildWords.ColumnBatch
open Engine Engine.RationalWords MachineKit.Control

/-- Cap, common step, cut widths/numerators, load values/residuals. -/
abbrev Input := Nat × Words × List Words × List Words × List Words × List Words
abbrev Output := List NormalizeBatch.Result

def cuts (x : Input) : Nat := x.2.2.1.length
def groups (x : Input) : Nat := x.2.2.2.2.1.length
def count (x : Input) : Nat := cuts x+groups x

def row (x : Input) (i : Nat) : NormalizeBatch.Row :=
  if i<cuts x then
    ((x.2.2.1[i]?).getD zero,(x.2.2.2.1[i]?).getD zero,((1,0),1))
  else
    ((x.2.2.2.2.1[i-cuts x]?).getD zero,(x.2.2.2.2.2[i-cuts x]?).getD zero,((4,0),1))

def prepare (x : Input) : NormalizeBatch.Env :=
  (x.1,x.2.1,count x,(List.range (count x)).map (row x))

def preparePlan : Algorithm prepare :=
  (Algorithm.fillRows count row).map (fun z => (z.1.1,z.1.2.1,count z.1,z.2))

def output (x : Input) : Output := (NormalizeBatch.build (prepare x)).2.2
def plan : Algorithm output := (preparePlan.thenDo NormalizeBatch.plan).map (fun z => z.2.2)

def work (x : Input) : Nat := 3*count x+6+NormalizeBatch.work (prepare x)

theorem plan_cost (x : Input) : plan.cost x = work x := by
  change count x+1+(2*count x+3)+1+NormalizeBatch.work (prepare x)+1 = _
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work :=
  plan.correct.bound (fun x => (plan_cost x).le)

instance : Growth work := by
  refine ⟨⟨1000,2,fun x => ?_⟩⟩
  let T := Formalgo.Lib.IR.inputMetric x+2
  have hT : 2≤T := by unfold T; omega
  have hx := (WordMetric.prod_iff _ _ _).mp (WordMetric.fits_metric x)
  have hcap := (WordMetric.nat_iff _ _).mp hx.1
  have hy := (WordMetric.prod_iff _ _ _).mp hx.2
  have hz := (WordMetric.prod_iff _ _ _).mp hy.2
  have hc := ((WordMetric.list_iff _ _).mp hz.1).1
  have hv := (WordMetric.prod_iff _ _ _).mp hz.2
  have hl := (WordMetric.prod_iff _ _ _).mp hv.2
  have hload := ((WordMetric.list_iff _ _).mp hl.1).1
  have hcount : count x≤2*T := by
    change x.2.2.1.length+x.2.2.2.2.1.length≤_
    exact (Nat.add_le_add hc hload).trans (by unfold T; omega)
  have hmax : Guard.cap x.1 ≤ T := max_le (by omega) (hcap.trans (by unfold T; omega))
  have hlog := (Nat.log2_le_self (Guard.cap x.1)).trans hmax
  have hfee : Guard.work (x.1,0,zero,zero)+4≤100*T := by
    change 24*((Guard.cap x.1).log2+1)+71+4≤_
    omega
  change 3*count x+6+(3*3+4+(7+1)+(count x+1)+1+
    count x*(2*7+3+3*(Guard.work (x.1,0,zero,zero)+4)+3+5)+3)≤_
  calc
    _ ≤ 3*(2*T)+6+(3*3+4+(7+1)+(2*T+1)+1+2*T*(2*7+3+3*(100*T)+3+5)+3) := by gcongr
    _ ≤ _ := by
      have hp : T≤T^2 := by simpa using Nat.pow_le_pow_right (show 1≤T by omega) (by decide : 1≤2)
      have h1 : 1≤T^2 := Nat.pow_pos (by omega)
      change _≤1000*T^2
      nlinarith

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.infer _) NormalizeBatch.cachedTree) (.infer _)

set_option maxHeartbeats 6000000 in
-- Project the indexed column fields into the previously checked tape region.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.BuildWords.ColumnBatch
