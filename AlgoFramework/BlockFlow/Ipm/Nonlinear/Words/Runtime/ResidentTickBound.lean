import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentEmitBound
import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentTickWords
import Engine.FixedGridTrialInvariant

/-! # Live-size envelope for the selected resident tick

The retained static tables bound every compact slice. The price and
block branches preserve all array lengths and satisfy one additive
cache and norm recurrence. The heap bound is affine in the updated
cache cap. These statements use raw size hypotheses, independent of
the sampler representation or any valid-domain premise. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Resident
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control
open ResidentSize

set_option synthInstance.maxSize 16384

private theorem szFst {A B : Type} [MachineKit.Control.Layout A] [MachineKit.Control.Layout B] {m : Nat} {x : A×B}
    (h : SizeOK m x) : SizeOK m x.1 := (SizeOK.pair_iff.mp h).1
private theorem szSnd {A B : Type} [MachineKit.Control.Layout A] [MachineKit.Control.Layout B] {m : Nat} {x : A×B}
    (h : SizeOK m x) : SizeOK m x.2 := (SizeOK.pair_iff.mp h).2
private theorem szNat {m x : Nat} (h : SizeOK m x) : x ≤ m :=
  (SizeOK.nat_iff.mp h).le
private theorem szParts {m : Nat} {x : Parts} (h : SizeOK m x) : magnitude x ≤ 2*m := by
  have ha := szNat (szFst h)
  have hb := szNat (szSnd h)
  unfold magnitude
  omega

theorem coordinate_cap (m : Nat) : 2*m ≤ invariantCoordinateCap m := by
  have h : m+1 ≤ (m+1)^3 := by
    simpa using Nat.pow_le_pow_right (show 1 ≤ m+1 by omega) (show 1 ≤ 3 by decide)
  unfold invariantCoordinateCap
  omega

theorem price_size {m : Nat} {s : TickWords.Static} (h : SizeOK m s) :
    PriceWithin (2*m) (invariantCoordinateCap m) s.2.1 s.2.2 := by
  have hn := szNat (szSnd (szSnd h))
  have hc := szNat (szFst (szFst (szSnd h)))
  have hw : 2*s.2.2*s.2.1.1 ≤ invariantCoordinateCap m := by
    calc
      _  ≤  2*(m+1)*(m+1) := by gcongr <;> omega
      _ ≤ _ := by
        have he : (m+1)^2 ≤ (m+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
        unfold invariantCoordinateCap
        rw [show 2*(m+1)*(m+1)=2*((m+1)^2) by ring]
        omega
  refine ⟨by omega,hw,?_⟩
  intro z hz
  have he := (Layout.RowForm.size_iff.mp (szSnd (szSnd (szFst (szSnd h))))).2.2 z hz
  exact ⟨szParts (szFst he),(szNat (szSnd he)).trans (by omega)⟩

private theorem slice_len {A : Type} (x : List Nat × List A) (i : Nat) :
    (Segments.slice x i).length ≤ x.2.length := by
  rw [Segments.slice_length]
  exact Segments.rowLength_le_payload _ _
private theorem slice_mem {A : Type} (x : List Nat × List A) (i : Nat) {u : A}
    (h : u∈Segments.slice x i) : u∈x.2 := by
  exact List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem local_size {m : Nat} {s : GlobalBlockTable.Table}
    (h : SizeOK m s) (i : Nat) :
    LocalWithin (2*m) (GlobalBlockTable.output (s,i)).1 (GlobalBlockTable.output (s,i)).2 := by
  have hm := Layout.RowForm.size_iff.mp (szSnd (szFst h))
  have hc := Layout.RowForm.size_iff.mp (szSnd (szFst (szSnd h)))
  have hr := Layout.RowForm.size_iff.mp (szSnd (szSnd (szSnd (szSnd h))))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (slice_len _ _).trans (by change s.1.2.length ≤ 2*m; omega)
  · exact (slice_len _ _).trans (by change s.2.1.2.length ≤ 2*m; omega)
  · exact (slice_len _ _).trans (by change s.2.2.2.2.length ≤ 2*m; omega)
  · intro u hu
    have he := hm.2.2 u (slice_mem _ _ hu)
    exact szParts (szSnd (szSnd he))
  · intro u hu
    have he := hc.2.2 u (slice_mem _ _ hu)
    exact (szNat (szSnd he)).trans (by omega)
  · intro u hu
    have he := hr.2.2 u (slice_mem _ _ hu)
    exact szParts (szSnd (szSnd he))

variable {f : Answer.Provider}

/-- The answer's live word bound depends only on the immutable
environment's initial cap. It is required solely on the branch
that evaluates the callback. -/
def AnswerWithin (f : Answer.Provider) : Prop :=
  ∀ (x : State) (m : Nat), SizeOK m x.1 → more x →
    Answer.activeBlock (select (request x)) →
    ∀ v∈f (select (request x)), magnitude v ≤ invariantCoordinateCap m

theorem selected_retains (x : State) : (select (request x)).1.2.2=x.2.2.1 := by
  change (CappedSelect.output (request x).1).2.2=x.2.2.1
  rw [CappedSelect.retained]
  rfl

theorem active_lengths (x : State) :
    mutableLengths (activeStep f x).2.2.1=mutableLengths x.2.2.1 := by
  let s := select (request x)
  change mutableLengths (Answer.complete f s).1.2.2=_
  by_cases hp : priceHit (s,[])
  · rw [Answer.complete_price s hp]
    change mutableLengths (PriceTransactionWords.output (priceArgs (s,[]))).1=_
    unfold PriceTransactionWords.output
    rw [price_lengths]
    exact congrArg mutableLengths (selected_retains x)
  · by_cases hb : Answer.activeBlock s
    · rw [Answer.complete_block s hb]
      change mutableLengths (GlobalBlockTable.Transaction.output (blockArgs (s,f s))).1=_
      unfold GlobalBlockTable.Transaction.output TransactionWords.output
      rw [apply_lengths,TransactionWords.updateInput_eq]
      exact congrArg mutableLengths (selected_retains x)
    · have hi : CappedSelect.options s.1.2.1 ≤ s.1.1.1 := by
        apply Nat.le_of_not_gt
        intro he
        exact hb ((Answer.active_iff s []).mpr ⟨hp,he⟩)
      rw [Answer.complete_idle s hi]
      exact congrArg mutableLengths (selected_retains x)

theorem active_live {m A L H : Nat} {x : State}
    (hf : AnswerWithin f) (hfix : SizeOK m x.1)
    (hlive : LiveWithin (invariantCoordinateCap m) A L H x.2.2.1)
    (hx : more x) :
    let C := 2*m
    let P := invariantCoordinateCap m
    let A' := A+cacheIncrement C P
    LiveWithin P A' (L+(2*C+1)*P)
      (H+(2*C+1)*blockLeafCap C P A') (activeStep f x).2.2.1 := by
  intro C P A'
  let s := select (request x)
  have hkeep : s.1.2.2=x.2.2.1 := selected_retains x
  have hs : LiveWithin P A L H s.1.2.2 := by rw [hkeep]; exact hlive
  have hpt : PriceWithin C P s.2.2.1 s.2.2.2 := by
    change PriceWithin C P x.1.2.2.1 x.1.2.2.2
    exact price_size (szSnd hfix)
  change LiveWithin P A' _ _ (Answer.complete f s).1.2.2
  by_cases hp : priceHit (s,[])
  · have he := price_live hpt hs s.1.2.1.1 s.1.1.1
    rw [Answer.complete_price s hp]
    change LiveWithin P A' _ _ (PriceTransactionWords.output (priceArgs (s,[]))).1
    have hW : 2*leafAllowance C P A ≤ (2*C+1)*blockLeafCap C P A' := by
      have h1 : leafAllowance C P A ≤ leafAllowance C P A' := by
        unfold leafAllowance A'
        gcongr
        exact Nat.le_add_right _ _
      by_cases hC : C=0
      · have hm : m=0 := by omega
        have hn := SizeOK.nat_iff.mp (szSnd (szSnd (szSnd hfix)))
        omega
      · unfold blockLeafCap
        calc
          _  ≤  2*leafAllowance C P A' := Nat.mul_le_mul_left _ h1
          _  ≤  _ := by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (by
              have hC' : 1 ≤ C := by omega
              exact (show 2 ≤ (2*C+1) by omega).trans (Nat.le_mul_of_pos_right _ (by omega)))
    exact he.widen le_rfl (Nat.le_add_right _ _)
      (Nat.add_le_add_left (by rw [Nat.add_mul]; omega) _)
      (Nat.add_le_add_left hW _)
  · by_cases hb : Answer.activeBlock s
    · rw [Answer.complete_block s hb]
      let b := GlobalBlockTable.Transaction.transactionInput (blockArgs (s,f s))
      change LiveWithin P A' _ _ (TransactionWords.output b).1
      have hEq := GlobalBlockTable.Transaction.input_eq (blockArgs (s,f s))
      have hl := local_size (szFst (szSnd hfix)) (blockIndex (s,f s))
      have hb' := emitted_live (x:=b) (by exact hpt) (by exact hs)
        (by exact hf x m hfix hx hb) (by exact hl)
      exact hb'.widen le_rfl le_rfl (Nat.add_le_add_left (by rw [Nat.add_mul]; omega) _) le_rfl
    · have hi : CappedSelect.options s.1.2.1 ≤ s.1.1.1 := by
        apply Nat.le_of_not_gt
        intro he
        exact hb ((Answer.active_iff s []).mpr ⟨hp,he⟩)
      rw [Answer.complete_idle s hi]
      exact hs.widen le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _) (Nat.le_add_right _ _)

end BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Resident
