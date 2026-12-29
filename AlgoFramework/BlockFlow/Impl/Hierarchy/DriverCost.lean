import BlockFlow.Impl.Hierarchy.DriverReplay
import BlockFlow.Impl.Hierarchy.MemberCost

/-! # A budget for the actual hierarchy loop

All calls see the same graph and tape. The price of the
level receives the exact top and inverse membership rows of
the prefix. Bound the remaining work by the public frame
limit, including the last materialization after the loop.
-/
namespace BlockFlow.Impl.Hierarchy.DriverWords
open Engine BlockFlow.Approx.Level

theorem suffix_mono (N c : Nat) {i j : Nat} (h : i ≤ j) :
    SuffixWords.budget N c i ≤ SuffixWords.budget N c j := by
  unfold SuffixWords.budget
  gcongr

theorem member_mono (N : Nat) {i j : Nat} (h : i ≤ j) :
    MemberWords.budget N i ≤ MemberWords.budget N j := by
  unfold MemberWords.budget
  dsimp only
  simp only [Nat.log2_eq_log_two]
  gcongr

def stepBudget (N c J price : Nat) :=
  SuffixWords.budget N c J + MemberWords.budget N J + 1 + 3 + 1 + price + 1 +
    (J*N+1+(2*(J*N)+3)+1)

def budget (N c J price : Nat) :=
  N+1+(2*N+3)+1 + (J*(stepBudget N c J price+2)+1) + (SuffixWords.budget N c J+1)

variable {N M : Nat} (G : Digraph N M) (a : Fin M → ℚ)
    (B r : Nat) (ctrl : Control) (xs : List Nat)
    {call : Call} {c J P : Nat} (p : Algorithm call)

def Priced (c P : Nat) : Prop :=
  ∀ (s : PrefixData N), FrameWords.Bounded c s → s.length ≤ (hierarchyStepsPlan N M B).value →
    ∀ i, p.cost (levelInput G a ctrl s xs i) ≤ P

theorem step_price (hk : Keeps call) (hp : Priced G a B ctrl xs p c P)
    (hj : (hierarchyStepsPlan N M B).value+1 ≤ J)
    (s : PrefixData N) (hs : FrameWords.Bounded c s)
    (hl : s.length ≤ (hierarchyStepsPlan N M B).value) (k i : Nat) :
    stepPrice p (state G a ctrl s xs c k i) ≤ stepBudget N c J P := by
  have hL : s.length ≤ J := by omega
  have hm := (MemberWords.work_le s c hs).trans
    (Nat.add_le_add (suffix_mono N c hL) (member_mono N hL))
  have hn : (call (levelInput G a ctrl s xs i)).2.1.length = N :=
    (hk _).2.2.1
  have hc : count (SuffixWords.input s c,(call (levelInput G a ctrl s xs i)).2.1) ≤ J*N := by
    change (FrameWords.data s).length + _ ≤ _
    rw [FrameWords.length,hn,← Nat.succ_mul]
    exact Nat.mul_le_mul_right N (by omega)
  unfold stepPrice stepBudget labels
  rw [invoke_eq G a ctrl s xs hs]
  change MemberWords.work (SuffixWords.input s c)+1+3+1+p.cost (levelInput G a ctrl s xs i)+1+
    appendPrice (SuffixWords.input s c,(call (levelInput G a ctrl s xs i)).2.1) ≤ _
  have hx := hp s hs hl i
  unfold appendPrice
  omega

-- Sketch: Preserve the prefix bound across the exact
-- step before paying for the following adaptive request.
theorem countdown_price (hk : Keeps call) (ha : Agrees G a B r ctrl call c)
    (hp : Priced G a B ctrl xs p c P) (hj : (hierarchyStepsPlan N M B).value+1 ≤ J)
    (k i : Nat) (s : PrefixData N) (hs : FrameWords.Bounded c s)
    (hl : s.length+k ≤ (hierarchyStepsPlan N M B).value+1) :
    Countdown.charge flag (step call) (stepPrice p) k (state G a ctrl s xs c k i) ≤
      k*(stepBudget N c J P+2)+1 := by
  induction k generalizing s i with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    have hl' : s.length ≤ (hierarchyStepsPlan N M B).value := by omega
    obtain ⟨t,j,ht,htl,_,he⟩ := advance G a B r ctrl s xs hk ha hs hl' k i
    rw [Countdown.charge,if_pos (show flag _ = 0 from rfl),he,Nat.succ_mul]
    have hx := step_price G a B ctrl xs p hk hp hj s hs hl' (k+1) i
    have hy := ih j t ht (by omega)
    omega

theorem charge_le (hk : Keeps call) (ha : Agrees G a B r ctrl call c)
    (hp : Priced G a B ctrl xs p c P) (hj : (hierarchyStepsPlan N M B).value+1 ≤ J)
    (hc : N ≤ c) (i : Nat) :
    charge p (input G a B ctrl xs c i) ≤ budget N c J P := by
  let k := (hierarchyStepsPlan N M B).value
  have hloop := countdown_price G a B r ctrl xs p hk ha hp hj k i
    (PrefixData.start N) (FrameWords.start_bounded hc) (by rw [Nat.add_comm]; exact le_rfl)
  obtain ⟨t,j,_,ht,_,he⟩ := prefix_exact G a B r ctrl xs hk ha hc i
  have hf := (SuffixWords.work_le (SuffixWords.input t c)).trans
    (suffix_mono N c (ht.le.trans hj))
  rw [charge,he]
  refine Nat.add_le_add (Nat.add_le_add le_rfl ?_) (Nat.add_le_add hf le_rfl)
  rw [input,start_eq]
  exact hloop.trans (Nat.add_le_add (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans hj)) le_rfl)

end BlockFlow.Impl.Hierarchy.DriverWords
