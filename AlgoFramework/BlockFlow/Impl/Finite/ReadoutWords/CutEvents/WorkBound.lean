import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.Work

/-! Local arithmetic work and coarse input growth for the complete physical event plan. -/

namespace BlockFlow.Impl.Finite.Outer.CutEventsWords
open Engine Engine.Library Engine.Library.FlatRuns MachineKit.Control

-- Sketch: A fixed-size arithmetic combination of the seven
-- local bills; actual sparse programs remain outside this proof.
private theorem combine_bills (A C D L p q r s t u v : ℕ)
    (h₁ : p ≤ 3*A+14*L+17) (h₂ : q ≤ (5*A+18)*D+12*A+33)
    (h₃ : r ≤ 3*A+5) (h₄ : s ≤ 3*C+11*A+13)
    (h₅ : t ≤ (5*C+18)*D+12*C+33) (h₆ : u ≤ 5*C+9)
    (h₇ : v ≤ 7*C+2*L+19) :
    p+q+r+s+t+u+v ≤ (5*D+29)*A+(5*D+27)*C+16*L+36*D+129 := by
  calc
    _ ≤ (3*A+14*L+17)+((5*A+18)*D+12*A+33)+(3*A+5)+(3*C+11*A+13)+
      ((5*C+18)*D+12*C+33)+(5*C+9)+(7*C+2*L+19) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add h₁ h₂) h₃) h₄) h₅) h₆) h₇
    _ = _ := by ring

-- Sketch: The first expansion reads exactly the original row count.
private theorem member_bill (x : Input) :
    memberExpandBill x ≤ 3*Expand.volume (memberInput x)+14*cutCount x+17 := by
  have hl : Expand.len (memberInput x)=cutCount x := by
    simp [Expand.len,memberInput,memberQueries]
  unfold memberExpandBill Expand.work
  rw [hl]
  omega

-- Sketch: Abstract the local radix arguments before propagating the
-- bound through the constant framing cost.
private theorem sort_bill (B D : ℕ) (x : Expand.Input) (hd : B.log2+1≤D) :
    FlatRuns.work (B,Expand.output x)+2 ≤ (5*Expand.volume x+18)*D+12*Expand.volume x+33 :=
  (Nat.add_le_add_right (runBill_expand B D x hd) 2).trans_eq (Nat.add_assoc _ 31 2)

-- Sketch: The second expansion's query enumeration reads only retained members.
private theorem expansion_bill (x : Expand.Input) (A : ℕ) (h : Expand.len x≤A) :
    Expand.work x+2 ≤ 3*Expand.volume x+11*A+13 := by
  unfold Expand.work
  have := Nat.mul_le_mul_left 11 h
  omega

-- Sketch: The final CSR output packs only singleton keys.
private theorem csr_bill (K C L : ℕ) (h : K≤C) :
    7*K+2*L+19 ≤ 7*C+2*L+19 := by
  have := Nat.mul_le_mul_left 7 h
  omega

-- Sketch: Separate the actual expansion and radix bills at their
-- local input before applying the abstract arithmetic combination.
set_option maxHeartbeats 8000000 in
theorem work_le (x : Input) :
    work x ≤ (5*radixBits x+29)*Expand.volume (memberInput x)+
      (5*radixBits x+27)*Expand.volume (candidateInput x)+
      16*cutCount x+36*radixBits x+129 := by
  obtain ⟨hR,hQ,hU,hX⟩ := lengths_le x
  let A := Expand.volume (memberInput x)
  let C := Expand.volume (candidateInput x)
  let D := radixBits x
  let L := cutCount x
  have h₁ := member_bill x
  have h₂ := sort_bill (cutCount x*memberBase x) D (memberInput x) (le_max_left _ _)
  have h₃ := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hR) 5
  have h₄ := expansion_bill (candidateInput x) A hQ
  have h₅ := sort_bill (cutCount x*edgeBase x) D (candidateInput x) (le_max_right _ _)
  have h₆ := Nat.add_le_add_right (Nat.mul_le_mul_left 5 hU) 9
  have h₇ := csr_bill (crossingKeys x).length C L hX
  unfold work
  refine combine_bills A C D L _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact h₁
  · simpa only [memberSortBill,memberKeys] using h₂
  · simpa only [decodeBill] using h₃
  · simpa only [candidateExpandBill,candidateInput,C] using h₄
  · simpa only [candidateSortBill,candidateKeys] using h₅
  · simpa only [crossingBill] using h₆
  · simpa only [outputBill] using h₇

/-- Coarse polynomial input growth, used solely by the word
compiler's size proof. Runtime work keeps its sparse measure. -/
-- Sketch: The first expansion is at most queries times source
-- payload. The second uses at most that many query entries.
-- Each digit count is smaller than the corresponding key bound
-- plus one.
theorem work_growth_bound (x : Input) :
    work x≤
      (5*(cutCount x*(memberBase x+edgeBase x)+1)+29)*(cutCount x*x.2.1.2.length)+
      (5*(cutCount x*(memberBase x+edgeBase x)+1)+27)*
        ((cutCount x*x.2.1.2.length)*x.2.2.2.length)+
      16*cutCount x+36*(cutCount x*(memberBase x+edgeBase x)+1)+129 := by
  have ha := Expand.volume_le (memberInput x)
  change Expand.volume (memberInput x)≤(memberQueries x).length*x.2.1.2.length at ha
  simp only [memberQueries,List.length_map,List.length_range] at ha
  have hc := Expand.volume_le (candidateInput x)
  change Expand.volume (candidateInput x)≤(eventQueries x).length*x.2.2.2.length at hc
  have hc' := hc.trans (Nat.mul_le_mul_right _ ((lengths_le x).2.1.trans ha))
  have hd : radixBits x≤cutCount x*(memberBase x+edgeBase x)+1 := by
    unfold radixBits
    rw [max_le_iff,Nat.mul_add]
    have h₁ := Nat.log2_le_self (cutCount x*memberBase x)
    have h₂ := Nat.log2_le_self (cutCount x*edgeBase x)
    omega
  apply (work_le x).trans
  gcongr

attribute [charge_atom] work

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 4000000 in
instance : Growth work := by
  letI : Growth (fun x : Input =>
      (5*(cutCount x*(memberBase x+edgeBase x)+1)+29)*(cutCount x*x.2.1.2.length)+
      (5*(cutCount x*(memberBase x+edgeBase x)+1)+27)*
        ((cutCount x*x.2.1.2.length)*x.2.2.2.length)+
      16*cutCount x+36*(cutCount x*(memberBase x+edgeBase x)+1)+129) := by
    unfold cutCount memberBase edgeBase vertices edges
    infer_instance
  exact Growth.of_le work_growth_bound

end BlockFlow.Impl.Finite.Outer.CutEventsWords
