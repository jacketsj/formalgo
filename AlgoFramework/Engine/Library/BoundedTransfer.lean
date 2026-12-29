import Engine.Library.LocalTransfer
import Engine.Library.ClosedSets

/-! Sending the largest available amount along a direction preserves the
capacity bounds and updates the cached inflows locally. -/

namespace Engine.Incidence

variable {V E : Type*} [DecidableEq V]

namespace TransferState

variable [DecidableEq E] (s : TransferState V E) (g : Incidence V E)
  (cap : E → Nat) (a : Direction E)

/-- Send as much as both the tail's nonnegative supply and the oriented
slack permit. -/
def send : TransferState V E :=
  s.move g a (min (s.balance (g.tail a)).toNat (slack cap s.vector a))

theorem Valid.send [Fintype E] {s : TransferState V E} {g : Incidence V E}
    {cap : E → Nat} (h : Valid g cap s) (a : Direction E) :
    Valid g cap (s.send g cap a) :=
  h.move a _ (min_le_right _ _)

theorem send_nonneg (P : V → Prop) (hz : ∀ i, P i → 0 ≤ s.balance i) :
    ∀ i, P i → 0 ≤ (s.send g cap a).balance i := by
  unfold send
  apply s.move_balance_nonneg g a _ P hz
  intro ht _
  have h := hz (g.tail a) ht
  have hd := min_le_left (s.balance (g.tail a)).toNat (slack cap s.vector a)
  omega

theorem send_balance_le (i : V) (hh : i ≠ g.head a) :
    (s.send g cap a).balance i ≤ s.balance i := by
  simp only [send, move_balance, debitCredit_apply, transfer]
  rw [if_neg (Ne.symm hh)]
  split <;> omega

theorem send_balance_other (i : V) (ht : i ≠ g.tail a) (hh : i ≠ g.head a) :
    (s.send g cap a).balance i = s.balance i :=
  s.move_balance_other g a _ i ht hh

/-- If a send between distinct vertices leaves supply at the tail, it has
used up all the slack in that direction. -/
theorem send_exhausted (h : g.tail a ≠ g.head a)
    (hp : 0 < (s.send g cap a).balance (g.tail a)) :
    slack cap (s.send g cap a).vector a = 0 := by
  simp only [send, move_balance, debitCredit_tail _ _ _ _ h] at hp
  simp only [send, move_vector, slack_move]
  omega

theorem send_slack_le (b : Direction E) (h : b ≠ flip a) :
    slack cap (s.send g cap a).vector b ≤ slack cap s.vector b :=
  slack_move_le_of_ne_flip cap s.vector a b _ h

end TransferState

variable [Fintype E] (g : Incidence V E)

/-- At a vertex with zero outgoing quantities, its net outgoing quantity
is nonpositive. -/
theorem net_nonpos_of_zero_out (x : E → Nat) (v : V)
    (h : ∀ e, g.src e = v → x e = 0) : g.net (fun e => (x e : Int)) v ≤ 0 := by
  unfold net
  apply Finset.sum_nonpos
  intro e _
  by_cases hs : g.src e = v
  · simp [h e hs]
  · simp only [transfer, if_neg hs, zero_sub, neg_nonpos]
    split <;> omega

/-- At a vertex with zero incoming quantities, its net outgoing quantity
is nonnegative. -/
theorem net_nonneg_of_zero_in (x : E → Nat) (v : V)
    (h : ∀ e, g.dst e = v → x e = 0) : 0 ≤ g.net (fun e => (x e : Int)) v := by
  unfold net
  apply Finset.sum_nonneg
  intro e _
  by_cases hd : g.dst e = v
  · simp [h e hd]
  · simp only [transfer, if_neg hd, sub_zero]
    split <;> omega

end Engine.Incidence
