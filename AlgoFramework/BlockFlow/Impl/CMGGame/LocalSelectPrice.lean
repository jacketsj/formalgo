import BlockFlow.Impl.CMGGame.LocalSelectWork

/-! Explicit sparse physical selector price. Each of the at most T
replayed matchings has at most one stride of records, followed by
linear local vertex scans. Only the public guard and floor bit
allowances multiply these record visits. -/

namespace BlockFlow.Impl.CMGGame.LocalSelectWords
open Engine Engine.RationalWords LocalFlagsWords

def unitPrice (b T : Nat) := 100000*(b+1)*(T+1)

-- Sketch: A guard capped by 2^b and a floor grid no larger than
-- that cap use logarithmic arithmetic on each retained record.
theorem price_sparse (x : Input) (n₀ m₀ b T : Nat)
    (hn : n x.2.1=n₀) (hv : HistoryReplay.n x.1=n₀)
    (hs : HistoryReplay.stride x.1=m₀+2*n₀) (ht : HistoryReplay.rounds x.1≤T)
    (hc : HistoryReplay.cap x.1=2^b) (hC : x.2.2.2=2^b)
    (hf : HistoryReplay.grid x.1≤2^b) :
    publicWork x≤unitPrice b T*(n₀+m₀+1) := by
  have hcap : Guard.cap (2^b)=2^b := max_eq_right Nat.one_le_two_pow
  have hl : (2^b:Nat).log2=b := by simp
  have hg : Guard.work (2^b,0,zero,zero)=24*(b+1)+71 := by simp [Guard.work,hcap,hl]
  have hfl : (HistoryReplay.grid x.1).log2≤b := by
    rw [← hl]
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right hf
  have hfloor : FloorGuard.work (HistoryReplay.cap x.1,HistoryReplay.grid x.1,zero)≤16*(2*b+4)+38 := by
    change 16*((HistoryReplay.grid x.1).log2+(Guard.cap (HistoryReplay.cap x.1)).log2+4)+38≤_
    rw [hc,hcap,hl]
    omega
  have hguard : Guard.work (HistoryReplay.cap x.1,0,zero,zero)=24*(b+1)+71 := by rw [hc,hg]
  have hR : HistoryReplay.updatePrice x.1≤(n₀+m₀+1)*(2000*(b+1)) := by
    unfold HistoryReplay.updatePrice
    dsimp only
    rw [hs,hv,hguard]
    have hfm := Nat.mul_le_mul_left n₀ (Nat.add_le_add_right hfloor 4)
    calc
      _ ≤ (m₀+2*n₀)*(5*(24*(b+1)+71)+29)+2*n₀*(24*(b+1)+71+4)+n₀*(16*(2*b+4)+38+4)+33 := by omega
      _ ≤ _ := by
        nlinarith [Nat.zero_le (b*n₀),Nat.zero_le (b*m₀)]
  have hstep : 3*n₀+3*(m₀+2*n₀)+HistoryReplay.updatePrice x.1+14≤(n₀+m₀+1)*(2048*(b+1)) := by nlinarith [Nat.zero_le (b*n₀),Nat.zero_le (b*m₀)]
  have hhist : HistoryReplay.work (x.1,[])≤3*n₀+8+T*((n₀+m₀+1)*(2048*(b+1))) := by
    unfold HistoryReplay.work
    dsimp only
    rw [hv,hs]
    exact Nat.add_le_add_left (Nat.mul_le_mul ht hstep) _
  unfold publicWork activeWork unitPrice
  rw [hn,hv,hC,hg]
  calc
    _ ≤ 15*n₀+25+(3*n₀+8+T*((n₀+m₀+1)*(2048*(b+1))))+3*n₀+
      400*(n₀+1)*(24*(b+1)+71+1)+3*n₀+15 := by omega
    _ ≤ _ := by
      nlinarith [Nat.zero_le (b*n₀),Nat.zero_le (b*m₀),Nat.zero_le (T*n₀),Nat.zero_le (T*m₀),Nat.zero_le (T*b),Nat.zero_le (T*b*n₀),Nat.zero_le (T*b*m₀)]

end BlockFlow.Impl.CMGGame.LocalSelectWords
