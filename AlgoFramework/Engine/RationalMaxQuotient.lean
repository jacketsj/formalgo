import Engine.RationalOrientedBox
import Engine.RationalZipExact
import Engine.RationalIndexFold
import Engine.PlanAllocation

/-!
# A shared numerator over maxima of two signed columns

Each denominator is the maximum of the absolute left value and the
right value. On canonical inputs, negation is a numerator swap and
comparison needs only cross products. Division is total at zero.
-/

namespace Engine.RationalWords.MaxQuotient

abbrev Input := Nat × Words × Nat × List IndexFold.Acc × List IndexFold.Acc
abbrev Output := ScatterFold.Acc

def positive (a : Words) : Words :=
  if a.1.1 ≤ a.1.2 then OrientedBox.opposite a else a

def larger (a b : Words) : Words :=
  let p := positive a
  let s := FixedGrid.scale b.2 p.1
  let t := FixedGrid.scale p.2 b.1
  if s.1 + t.2 ≤ s.2 + t.1 then b else p

theorem positive_encode (a : ℚ) : positive (encode a) = encode |a| := by
  have h := le_encode a 0
  rw [show encode 0 = zero by rfl] at h
  simp [le,FixedGrid.le,FixedGrid.scale,zero] at h
  unfold positive
  simp only [h,OrientedBox.opposite_encode]
  split
  · rw [abs_of_nonpos (by assumption)]
  · rw [abs_of_pos (by linarith)]

theorem larger_encode (a b : ℚ) : larger (encode a) (encode b) = encode (max |a| b) := by
  have h (u v : Words) :
      larger u v = if le (positive u,v) then v else positive u := by
    simp [larger,le,FixedGrid.le]
  rw [h,positive_encode,le_encode]
  simp [max_def,apply_ite encode]

def row (x : Input) (i : Nat) : Words :=
  larger (Coordinates.read x.2.2.2.1 i).2 (Coordinates.read x.2.2.2.2 i).2

def aligned (x : Input) : ZipFold.Input :=
  ((x.1,x.2.2.1,4,(List.range x.2.2.1).map (row x)),1,List.replicate x.2.2.1 x.2.1)

def prepare : Algorithm aligned :=
  ((Algorithm.fillRows (fun x => x.2.2.1) row).thenDo
    (Algorithm.appendRows (fun z : Input × List Words => z.1.2.2.1) (fun z => z.1.2.1))).map
    (fun z => ((z.1.1.1,z.1.1.2.2.1,4,z.1.2),1,z.2))

def output (x : Input) : Output := (ZipFold.output (aligned x)).2

def zip : Algorithm ZipFold.output := ⟨ZipFold.controller,ZipFold.work,ZipFold.solves⟩

def plan : Algorithm output := (prepare.thenDo zip).map Prod.snd

def work (x : Input) := x.2.2.1 * (Guard.work (x.1,0,zero,zero)+10)+13

theorem plan_cost (x : Input) : plan.cost x = work x := by
  let n := x.2.2.1
  change n+1+(2*n+3)+(n+1+(2*n+3))+1 +
    (n*(Guard.work (x.1,0,zero,zero)+4)+3)+1 = _
  unfold work n
  ring

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound fun x => (plan_cost x).le

end Engine.RationalWords.MaxQuotient
