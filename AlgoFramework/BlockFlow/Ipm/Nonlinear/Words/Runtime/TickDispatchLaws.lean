import BlockFlow.Ipm.Nonlinear.Words.Runtime.TickDispatchWords

/-! # Branch equations and public charges for a supplied-answer tick -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Ipm.Nonlinear.Cap.Stored

/-- Only a recognized block branch uses the block allowance. Idle,
stop, and rejection have the fixed dispatcher charge. -/
theorem dispatchWork_le (x : Input) (P B : Nat)
    (hp : priceHit x → PriceTransactionWords.work (priceArgs x)≤P)
    (hb : ¬priceHit x → blockHit x → GlobalBlockTable.Transaction.work (blockArgs x)≤B) :
    dispatchWork x≤P+4+(if ¬priceHit x ∧ blockHit x then B else 0) := by
  unfold dispatchWork
  by_cases h : priceHit x
  · have hu := hp h
    simp [h]
    omega
  · by_cases hs : blockHit x
    · have hu := hb h hs
      simp [h,hs]
      omega
    · simp [h,hs]

theorem work_le (x : TickInput) (P B : Nat)
    (hp : priceHit (select x.1,x.2) → PriceTransactionWords.work (priceArgs (select x.1,x.2))≤P)
    (hb : ¬priceHit (select x.1,x.2) → blockHit (select x.1,x.2) →
      GlobalBlockTable.Transaction.work (blockArgs (select x.1,x.2))≤B) :
    work x≤CappedSelect.work x.1.1+P+4+(if ¬priceHit (select x.1,x.2) ∧ blockHit (select x.1,x.2) then B else 0) := by
  have h := dispatchWork_le (select x.1,x.2) P B hp hb
  unfold work
  omega

def addressed (a : Layout) (p q D j b : Nat) (z : Mutable) (s : Static) (ans : List Parts) : Input :=
  ((((j,b),a.env p q D,z),s),ans)

/-- For an actual recognized option, the two physical dispatch
branches implement the source handler on the supplied local answer. -/
theorem dispatch_act (a : Layout) (p q D b : Nat) (z : Mutable)
    (rows : List LocalBlock.Data) (hr : rows.length=q) (pt : PriceTable) (n : Nat)
    (ans : List Parts) (l : Fin (p+q)) :
    state (dispatch (addressed a p q D l.val b z (GlobalBlockTable.pack rows,pt,n) ans)) =
      (handlers pt n (LocalBlock.handler pt n rows (fun _ _ => ans))).act a p q z l := by
  induction l using Fin.addCases with
  | left j =>
    have h : priceHit (addressed a p q D (Fin.castAdd q j).val b z (GlobalBlockTable.pack rows,pt,n) ans) := j.isLt
    rw [dispatch_price _ h]
    simp only [Handlers.act,Fin.addCases_left,handlers]
    rfl
  | right i =>
    let x := addressed a p q D (Fin.natAdd p i).val b z (GlobalBlockTable.pack rows,pt,n) ans
    have hp : ¬priceHit x := by change ¬p+i.val<p; omega
    have hb : blockHit x := by change p+i.val<p+q; omega
    have hk : blockIndex x=i.val := by change p+i.val-p=i.val; omega
    have hi : i.val<rows.length := hr.symm ▸ i.isLt
    change state (dispatch x)=_
    rw [dispatch,if_neg hp,if_pos hb]
    change (GlobalBlockTable.Transaction.output ((GlobalBlockTable.pack rows,blockIndex x),pt,n,a.shape p q,z,ans)).1=_
    rw [hk,GlobalBlockTable.Transaction.state_of rows hi]
    have he : Storage.read rows i.val=rows[i.val] := by simp [Storage.read,Coordinates.read,hi]
    simp only [Handlers.act,Fin.addCases_right,handlers,LocalBlock.handler,he]

variable {D : Nat}

/-- The sampler is executed once. Its recognized code determines
which transaction runs, and the supplied answer is the one for that
selected block. The addressable result keeps the actual fuel. -/
theorem tick_act (a : Layout) (p q : Nat) (z : Mutable) (b : Nat) (draw : Draw D)
    (rows : List LocalBlock.Data) (hr : rows.length=q) (pt : PriceTable) (n : Nat) (ans : List Parts)
    (l : Fin (p+q)) (hc : (CappedSelect.output (a.packed p q z b draw)).1.1=l.val) :
    state (tick (((a.packed p q z b draw),(GlobalBlockTable.pack rows,pt,n)),ans)) =
      (handlers pt n (LocalBlock.handler pt n rows (fun _ _ => ans))).act a p q z l := by
  let y := CappedSelect.output (a.packed p q z b draw)
  have hy : y=((l.val,y.1.2),a.env p q D,z) := Prod.ext (Prod.ext hc rfl) (CappedSelect.retained _)
  unfold tick select
  change state (dispatch ((y,GlobalBlockTable.pack rows,pt,n),ans))=_
  rw [hy]
  exact dispatch_act a p q D y.1.2 z rows hr pt n ans l

theorem tick_inactive (a : Layout) (p q : Nat) (z : Mutable) (b : Nat) (draw : Draw D)
    (s : Static) (ans : List Parts) (hc : p+q≤(CappedSelect.output (a.packed p q z b draw)).1.1) :
    state (tick (((a.packed p q z b draw),s),ans))=z := by
  unfold tick
  rw [dispatch_idle _]
  · exact congrArg Prod.snd (CappedSelect.retained (a.packed p q z b draw))
  · change CappedSelect.options (CappedSelect.output (a.packed p q z b draw)).2.1≤_
    rw [CappedSelect.retained]
    exact hc

theorem tick_result (x : TickInput) : result (tick x)=(CappedSelect.output x.1.1).1 := by
  unfold tick
  rw [dispatch_retained (select x.1,x.2)]
  rfl

end BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords
