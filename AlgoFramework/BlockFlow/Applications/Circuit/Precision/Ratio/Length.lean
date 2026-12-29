import BlockFlow.Applications.Circuit.Precision.Ratio.Packet

/-! # Word counts for rational circuit packets -/
namespace BlockFlow.Applications.Circuit.Precision.Rational
open Engine Formalgo Formalgo.Lib.IR MachineKit.Control FloatWords

theorem packet_length {J W : ℕ} (b Q : ℕ) (c : Circuit J) (rs : List RatRow)
    (hrows : RowsRep W c.dag rs) (input : Fin J → SignedRatio.Ratio) :
    (words (packet b W Q c rs input)).length = 3*J + 6*c.size + 6 := by
  let C := Physical.Width.cap b (b+2*Nat.clog 2 Q+3) (2*W+1) c.size Q
  have hhead : (words (b,scale b,C,c.out.val)).length = 4 := rfl
  change (words (b,scale b,C,c.out.val) ++ (words (List.ofFn input) ++ words rs)).length = _
  simp only [List.length_append,hhead]
  rw [WordMetric.listLength _ (k := 3) (fun _ => rfl),
    WordMetric.listLength _ (k := 6) (fun _ => rfl),List.length_ofFn,hrows.length]
  omega

theorem total_bound {work : Packet → ℕ} {J W : ℕ} (b Q : ℕ) (c : Circuit J)
    (rs : List RatRow) (hrows : RowsRep W c.dag rs)
    (input : Fin J → SignedRatio.Ratio) (A : ℕ)
    (h : work (packet b W Q c rs input) ≤
      (J+c.size)*(4*b+14*W+50)+13+A*(J+c.size+1)*(2*b+2*Nat.clog 2 Q+4)) :
    total work (packet b W Q c rs input) ≤
      (4*A+70)*(J+c.size+1)*(b+W+Nat.clog 2 Q+1) := by
  unfold total
  rw [packet_length b Q c rs hrows]
  ring_nf at h ⊢
  omega

end BlockFlow.Applications.Circuit.Precision.Rational
