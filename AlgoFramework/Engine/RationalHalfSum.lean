import Engine.RationalBalance

/-! # Half-sums on aligned rational columns

The first argument is mutable. Allocate the common denominator once
per coordinate and carry the success flag through the division.
-/

namespace Engine.RationalWords.HalfSum

abbrev Input := Nat × Nat × List Words × List Words

def addition (x : Input) : ZipFold.Input := ((x.1,x.2.1,1,x.2.2.2),1,x.2.2.1)

def two : Words := ((2,0),1)

def division (z : ZipFold.Input) : ZipFold.Input :=
  ((z.1.1,z.1.2.1,4,List.replicate z.1.2.1 two),z.2)

def output (x : Input) := (ZipFold.output (division (ZipFold.output (addition x)))).2

def denom : Algorithm division :=
  (Algorithm.appendRows (fun z : ZipFold.Input => z.1.2.1) (fun _ => two)).map
    (fun z => ((z.1.1.1,z.1.1.2.1,4,z.2),z.1.2))

def plan : Algorithm output :=
  (((Balance.subtract.prepare addition).thenDo denom).thenDo Balance.subtract).map Prod.snd

def work (x : Input) := x.2.1 * (2*Guard.work (x.1,0,zero,zero)+11)+13

theorem plan_cost (x : Input) : plan.cost x = work x := by
  let n := x.2.1
  let g := Guard.work (x.1,0,zero,zero)
  change 1 + (n*(g+4)+3) + (n+1+(2*n+3)+1) + (n*(g+4)+3) + 1 = n*(2*g+11)+13
  ring

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound fun x => (plan_cost x).le

end Engine.RationalWords.HalfSum
