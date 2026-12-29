import BlockFlow.Impl.Finite.Serialization.CheckedRetry
import BlockFlow.Impl.Finite.RetryCoordinates
import BlockFlow.Impl.Finite.OwnedWord

/-! The checked raw retry guard certifies the physical program's
full launch cost, including encoding the header and tape. Its
successful buffer inherits the same unconditional natural-word
coordinate cap as the arbitrary-tape finite solver. -/

namespace Engine.FixedGrid.Storage.Retry
open Engine Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Portable
open BlockFlow.Impl.Finite

private theorem words_pair_length {A B : Type} [Code A ℕ] [Code B ℕ] (x : A × B) :
    (words x).length=(words x.1).length+(words x.2).length := by
  change (words x.1 ++ words x.2).length=_
  exact List.length_append

private theorem words_fixed_list_length {A : Type} [Code A ℕ] [Layout A] [Layout.Flat A] (xs : List A) :
    (words xs).length=Layout.width (A:=A)*xs.length+1 := by
  rw [words_rows,List.length_cons,length_payload]

set_option synthInstance.maxSize 8192 in
/-- The actual primitive header encoding is shorter than its
charged fresh-copy pass. This includes every sparse data array. -/
-- Sketch: Each flat record has at most seven words; the fixed
-- scalar fields and all list lengths fit the copy overhead.
theorem header_words_le_clone (h : Header) : (words h).length ≤ headerCloneWork h := by
  rw [headerCloneWork_eq]
  simp only [words_pair_length,words_fixed_list_length,Row.words_length]
  simp only [show Layout.width (A:=ℕ)=1 from rfl,
    show Layout.width (A:=Parts)=2 from rfl,
    show Layout.width (A:=Entry)=3 from rfl,
    show Layout.width (A:=Assemble.Meta)=5 from rfl,
    show Layout.width (A:=Launch.Controls)=20 from rfl,
    show Layout.width (A:=ℕ × ℕ × ℕ × Residual.CheckControls)=6 from rfl,
    Nat.one_mul]
  omega

/-- The physical launch reads the whole header, two counts and
the actual list of random digits. -/
-- Sketch: Add the two scalar words and the length-tagged tape.
theorem input_words_length (h : Header) (r width : ℕ) (xs : List ℕ) :
    (words ((h,r,width,xs) : Input)).length=(words h).length+xs.length+3 := by
  simp only [words_pair_length,words_fixed_list_length,Row.words_length]
  simp only [show Layout.width (A:=ℕ)=1 from rfl,
    show Layout.width (A:=Parts)=2 from rfl,
    show Layout.width (A:=Entry)=3 from rfl,
    show Layout.width (A:=Assemble.Meta)=5 from rfl,
    show Layout.width (A:=Launch.Controls)=20 from rfl,
    show Layout.width (A:=ℕ × ℕ × ℕ × Residual.CheckControls)=6 from rfl,
    Nat.one_mul]
  omega

/-- Passing all three raw guard tests yields the actual attempt
limits needed for every intermediate solver coordinate. -/
-- Sketch: The support check bounds the assembled row lengths;
-- the fixed parameter test bounds the coefficients and caps.
theorem retryCheck_limits (h : Header) (r width s b budget : ℕ)
    (hc : (retryCheck h r width s b budget).value=true) : Attempt.Limits h.1 s b := by
  obtain ⟨hs,hpar,_⟩ := (retryCheck_ok h r width s b budget).mp hc
  obtain ⟨hm,hp,hr⟩ := (parameterOK_ok h (2^b)).mp hpar
  exact ⟨fun a ha => (WordMetric.fits_metric _ a ha).trans hm,
    hp,hr,rowLengthsOK_support h s hs⟩

/-- The accepted natural flag from an actual guarded retry has
bounded physical coordinate numerators on arbitrary tapes. -/
-- Sketch: Erase the natural flag and use the existing
-- all-tape coordinate invariant with the checked limits.
theorem retryCheck_coordinates (h : Header) (r width s b budget : ℕ)
    (hc : (retryCheck h r width s b budget).value=true) (xs : List ℕ)
    {z : Dynamic} (hz : AttemptSpec.readFlag (flagResult (h,r,width,xs))=some z) :
    CoordinatesWithin (2^b) z := by
  rw [flag_eq,AttemptSpec.readFlag_eq] at hz
  exact observe_coordinates (h,r,width,xs) (retryCheck_limits h r width s b budget hc) hz

/-- The actual input load and owned retry charge together fit
twice the passed work budget plus the actual tape length. -/
-- Sketch: A positive retry count funds at least one complete
-- header clone in the raw allowance. Use the exact word count
-- and the existing guard's actual solver work bound.
theorem retryCheck_total (h : Header) (r width s b budget : ℕ)
    (hc : (retryCheck h r width s b budget).value=true) (hr : 0<r)
    (xs : List ℕ) :
    total controllerWork (h,r,width,xs) ≤ 2*budget+xs.length+4 := by
  have hraw := ((retryCheck_ok h r width s b budget).mp hc).2.2
  have hcopy : headerCloneWork h ≤ rawRetryFee h r width s b := by
    unfold rawRetryFee
    apply le_trans (Nat.le_add_right (headerCloneWork h) _)
    apply le_trans (Nat.le_mul_of_pos_left _ hr)
    exact Nat.le_add_right _ _
  have hwords := (header_words_le_clone h).trans (hcopy.trans hraw)
  have hw := retryCheck_work h r width s b budget xs hc
  unfold total
  rw [input_words_length]
  omega

end Engine.FixedGrid.Storage.Retry
