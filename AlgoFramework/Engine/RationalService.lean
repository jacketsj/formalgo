import Engine.RationalArithmeticPlan

/-! Finite dispatcher for the elementary exact rational operations.
The tags encode literal, add, subtract, multiply, divide, absolute value,
and comparison in that order. Unknown tags produce the failure flag.
Operands are canonical rational words at the typed source boundary. -/

namespace Engine.RationalWords.Service
open Engine.RationalWords

abbrev Query := Nat × BinInput
abbrev Reply := Nat × Words × Nat

def scalar (x : Words) : Reply := (1, x, 0)
def comparison (b : Bool) : Reply := (1, zero, if b then 1 else 0)
def failure : Reply := (0, zero, 0)

def reply (x : Query) : Reply :=
  if x.1 = 0 then scalar x.2.1
  else if x.1 = 1 then scalar (add x.2)
  else if x.1 = 2 then scalar (sub x.2)
  else if x.1 = 3 then scalar (mul x.2)
  else if x.1 = 4 then scalar (div x.2)
  else if x.1 = 5 then scalar (abs x.2.1)
  else if x.1 = 6 then comparison (le x.2)
  else failure

private def zeroPlan : Algorithm (fun x : Query => scalar x.2.1) :=
  Algorithm.act (fun x : Query => scalar x.2.1)
private def addReply : Algorithm (fun x : Query => scalar (add x.2)) :=
  (addPlan.prepare Prod.snd).map scalar
private def subReply : Algorithm (fun x : Query => scalar (sub x.2)) :=
  (subPlan.prepare Prod.snd).map scalar
private def mulReply : Algorithm (fun x : Query => scalar (mul x.2)) :=
  (mulPlan.prepare Prod.snd).map scalar
private def divReply : Algorithm (fun x : Query => scalar (div x.2)) :=
  (divPlan.prepare Prod.snd).map scalar
private def absReply : Algorithm (fun x : Query => scalar (abs x.2.1)) :=
  (absPlan.prepare (fun x : Query => x.2.1)).map scalar
private def compareWords (x : BinInput) : Reply :=
  let a := FixedGrid.scale x.2.2 x.1.1
  let b := FixedGrid.scale x.1.2 x.2.1
  (1, zero, if a.1 + b.2 ≤ a.2 + b.1 then 1 else 0)

private theorem compareWords_eq (x : BinInput) : compareWords x = comparison (le x) := by
  simp [compareWords, comparison, le, FixedGrid.le]

private def leReply : Algorithm (fun x : Query => comparison (le x.2)) :=
  (Algorithm.act (fun x : Query => compareWords x.2)).congr (fun x => compareWords_eq x.2)

def plan : Algorithm reply :=
  Algorithm.branch (fun x : Query => x.1 = 0) zeroPlan
    (Algorithm.branch (fun x : Query => x.1 = 1) addReply
      (Algorithm.branch (fun x : Query => x.1 = 2) subReply
        (Algorithm.branch (fun x : Query => x.1 = 3) mulReply
          (Algorithm.branch (fun x : Query => x.1 = 4) divReply
            (Algorithm.branch (fun x : Query => x.1 = 5) absReply
              (Algorithm.branch (fun x : Query => x.1 = 6) leReply
                (Algorithm.act (fun _ => failure))))))))

def work (x : Query) : Nat := binaryWork x.2 + 9

theorem plan_cost (x : Query) : plan.cost x ≤ work x := by
  have h₁ := addPlan_cost x.2
  have h₂ := subPlan_cost x.2
  have h₃ := mulPlan_cost x.2
  have h₄ := divPlan_cost x.2
  have h₅ := absPlan_cost x.2.1
  have h₆ : unaryWork x.2.1 ≤ binaryWork x.2 := by unfold unaryWork binaryWork; omega
  have hbase : 24 ≤ binaryWork x.2 := by unfold binaryWork; omega
  change 1 + max 1 (1 + max (1 + addPlan.cost x.2 + 1)
    (1 + max (1 + subPlan.cost x.2 + 1)
      (1 + max (1 + mulPlan.cost x.2 + 1)
        (1 + max (1 + divPlan.cost x.2 + 1)
          (1 + max (1 + absPlan.cost x.2.1 + 1) (1 + max 1 1)))))) ≤ _
  unfold work
  omega

theorem work_le_bits {x : Query} {w v : Nat} (ha : SignedRatio.Fits x.2.1 w)
    (hb : SignedRatio.Fits x.2.2 v) : work x ≤ 12 * (w + v + 3) + 33 := by
  have h := binaryWork_le_bits ha hb
  unfold work
  omega

end Engine.RationalWords.Service
