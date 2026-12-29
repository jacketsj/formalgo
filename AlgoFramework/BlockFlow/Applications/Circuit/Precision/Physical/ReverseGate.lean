import BlockFlow.Applications.Circuit.Precision.Physical.ForwardGate

/-! A normalized reverse gate emits two signed contributions and a
mode. The emitted scalars occupy a fixed-size frame, and the caller
performs the addressed additions sequentially. In particular two
coincident predecessors are charged and updated twice. -/
namespace BlockFlow.Applications.Circuit.Precision.Physical
open Engine Engine.FixedGrid FloatWords MachineKit.Control

abbrev BackReq := Nat × Nat × Words × Words × Parts
-- scale, tag, left, right, consumed adjoint
abbrev Contributions := Nat × Parts × Parts
-- mode 0: none, 1: input gradient, 2: two predecessors.

def backTag (q : BackReq) : Nat := q.2.1
def backOperands (q : BackReq) : FloatWords.Input := (q.1,q.2.2.1,q.2.2.2.1)
def adjoint (q : BackReq) : Parts := q.2.2.2.2

def sumTransfers (q : BackReq) (r : Nat) : Contributions :=
  (2,transferWords q.1 (adjoint q) r,transferWords q.1 (adjoint q) (q.1-r))
def sumContrib (q : BackReq) : Contributions := sumTransfers q (shareWords (backOperands q))
def zeroContrib : Contributions := (0,(0,0),(0,0))
def inputContrib (q : BackReq) : Contributions := (1,adjoint q,(0,0))
def mulContrib (q : BackReq) : Contributions := (2,adjoint q,adjoint q)
def divContrib (q : BackReq) : Contributions := (2,adjoint q,negate (adjoint q))

def backEval (q : BackReq) : Contributions :=
  if backTag q=0 then inputContrib q else
  if backTag q=2 then
    if (backOperands q).2.1.2=0 ∧ (backOperands q).2.2.2=0 then zeroContrib else sumContrib q
  else if backTag q=3 then
    if (backOperands q).2.1.2=0 ∨ (backOperands q).2.2.2=0 then zeroContrib else mulContrib q
  else if backTag q=4 then
    if (backOperands q).2.1.2=0 then zeroContrib else divContrib q
  else zeroContrib

abbrev ShareFrame := Nat × BackReq

def sharePrepare (q : BackReq) : FloatWords.Input × BackReq := (backOperands q,q)
def firstTransfer (x : ShareFrame) : RatioInput × ShareFrame :=
  ((x.1,adjoint x.2,x.2.1),x)
def secondTransfer (x : Parts × ShareFrame) : RatioInput × Parts :=
  ((x.2.2.1-x.2.1,adjoint x.2.2,x.2.2.1),x.1)

noncomputable def sumRegion : VerifiedRegion sumContrib :=
  (((((verified_action(sharePrepare)).thenDo (shareRegion.first BackReq)).thenDo
    (verified_action(firstTransfer))).thenDo (transferRegion.first ShareFrame)).thenDo
    ((verified_action(secondTransfer)).thenDo ((transferRegion.first Parts).thenDo
      (verified_action(fun x : Parts × Parts => (2,x.2,x.1)))))).congr (fun _ => rfl)

noncomputable def noContribRegion : VerifiedRegion (fun _ : BackReq => zeroContrib) :=
  verified_action(fun _ : BackReq => zeroContrib)
noncomputable def sumGuard : CheckedProbe (fun q : BackReq =>
    (backOperands q).2.1.2=0 ∧ (backOperands q).2.2.2=0) :=
  compile_checked_probe(fun q : BackReq => (backOperands q).2.1.2=0 ∧ (backOperands q).2.2.2=0)
noncomputable def mulGuard : CheckedProbe (fun q : BackReq =>
    (backOperands q).2.1.2=0 ∨ (backOperands q).2.2.2=0) :=
  compile_checked_probe(fun q : BackReq => (backOperands q).2.1.2=0 ∨ (backOperands q).2.2.2=0)
noncomputable def divGuard : CheckedProbe (fun q : BackReq => (backOperands q).2.1.2=0) :=
  compile_checked_probe(fun q : BackReq => (backOperands q).2.1.2=0)

noncomputable def backRegion : VerifiedRegion backEval :=
  VerifiedRegion.branch (fun q => backTag q=0) (compile_checked_probe(fun q : BackReq => backTag q=0))
    (verified_action(inputContrib))
    (VerifiedRegion.branch (fun q => backTag q=2) (compile_checked_probe(fun q : BackReq => backTag q=2))
      (VerifiedRegion.branch _ sumGuard noContribRegion sumRegion)
      (VerifiedRegion.branch (fun q => backTag q=3) (compile_checked_probe(fun q : BackReq => backTag q=3))
        (VerifiedRegion.branch _ mulGuard noContribRegion (verified_action(mulContrib)))
        (VerifiedRegion.branch (fun q => backTag q=4) (compile_checked_probe(fun q : BackReq => backTag q=4))
          (VerifiedRegion.branch _ divGuard noContribRegion (verified_action(divContrib))) noContribRegion)))

theorem sum_cost (b W : Nat) (q : BackReq) (hS : q.1=scale b)
    (ha : Valid b (backOperands q).2.1) (hc : Valid b (backOperands q).2.2)
    (ht : magnitude (adjoint q) ≤ 2^W) : sumRegion.plan.cost q ≤ 22*b+8*W+51 := by
  let a := (backOperands q).2.1
  let c := (backOperands q).2.2
  let t := adjoint q
  have he : backOperands q=(scale b,a,c) := by simp [backOperands,hS,a,c]
  let r := shareWords (scale b,a,c)
  have hr := share_le b a c ha hc
  have h1 := share_work_bits b a c ha hc
  have h2 := transfer_work_bits b W t r hr ht
  have h3 := transfer_work_bits b W t (scale b-r) (Nat.sub_le _ _) ht
  change 1+shareWork (backOperands q)+1+ofRatioWork (shareWords (backOperands q),t,q.1)+
    (1+(ofRatioWork (q.1-shareWords (backOperands q),t,q.1)+1)) ≤ _
  rw [he,hS]
  dsimp only [r] at h2 h3
  omega

theorem back_cost (b W : Nat) (q : BackReq) (hS : q.1=scale b)
    (ha : Valid b (backOperands q).2.1) (hc : Valid b (backOperands q).2.2)
    (ht : magnitude (adjoint q) ≤ 2^W) : backRegion.plan.cost q ≤ 22*b+8*W+56 := by
  have h := sum_cost b W q hS ha hc ht
  change 1+(if backTag q=0 then 1 else 1+(if backTag q=2 then
    1+(if (backOperands q).2.1.2=0 ∧ (backOperands q).2.2.2=0 then 1 else sumRegion.plan.cost q)
    else 1+(if backTag q=3 then 1+(if (backOperands q).2.1.2=0 ∨ (backOperands q).2.2.2=0 then 1 else 1)
    else 1+(if backTag q=4 then 1+(if (backOperands q).2.1.2=0 then 1 else 1) else 1)))) ≤ _
  split_ifs <;> omega

end BlockFlow.Applications.Circuit.Precision.Physical
