import BlockFlow.Impl.CMGSelector.SelectWordMachine
import BlockFlow.Impl.CMGSelector.SelectWordReference
import BlockFlow.Impl.CMGSelector.ParameterWordExact
import Engine.Library.FlatRuns.Correct

/-! # Exact complete physical RST cut selection

The common cap covers the represented scalar prefix and the
constant-depth threshold formulas. A fully materialized cut
contains the original ordered active prefixes. The physical
word region agrees with the exact rational method result.
-/

namespace BlockFlow.Impl.CMGSelector.SelectWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Spec
open PrefixWords (mass moment center energySum negativeSum)
open ThresholdWords (near far oriented)
open ThresholdAssemble (nearMass massTerm)

variable {n : Nat}

def total (d p : Fin n → ℚ) (active : List (Fin n)) := energySum d p (center d p active) active
def neg (d p : Fin n → ℚ) (active : List (Fin n)) := negativeSum d p (center d p active) active
def radius (d p : Fin n → ℚ) (active : List (Fin n)) := total d p active/(9*mass d active)
def reflect (d p : Fin n → ℚ) (active : List (Fin n)) : Bool := decide (¬ total d p active/2 ≤ neg d p active)

structure Fits (C : Nat) (d p : Fin n → ℚ) (active : List (Fin n)) : Prop where
  prefixFit : PrefixWords.Fits C d p active
  two : Guard.within C (encode (2:ℚ))
  nine : Guard.within C (encode (9:ℚ))
  nineQuarter : Guard.within C (encode ((9:ℚ)/4))
  halfEnergy : Guard.within C (encode (total d p active/2))
  halfMass : Guard.within C (encode (mass d active/2))
  denominator : Guard.within C (encode (9*mass d active))
  rad : Guard.within C (encode (radius d p active))
  threshold : Guard.within C (encode ((9/4)*radius d p active))
  nearPrefix : ∀ i ≤ active.length, Guard.within C (encode (nearMass d p (center d p active)
    (radius d p active) (reflect d p active) (active.take i)))

/-- The public active payload of a bounded cut cursor. -/
def selected (s : Radix.Cursor) : List Nat := s.2.take s.1

-- Sketch: The prefix supplies the exact scalar state. In the
-- zero-energy branch the copied original active list is exact.
-- Otherwise the parameter tape and the classified row circuit
-- produce the exact selected cursor buffers.
theorem output_exact (C : Nat) (d p : Fin n → ℚ) (active : List (Fin n)) (h : Fits C d p active) :
    let y := output (MomentWords.source C d p active)
    y.1 = MomentWords.source C d p active ∧ y.2.1 = 1 ∧
      selected y.2.2.1 = (chosen d p active).left.map Fin.val ∧
      selected y.2.2.2 = (chosen d p active).right.map Fin.val := by
  let x := MomentWords.source C d p active
  let S := mass d active
  let μ := center d p active
  let Q := total d p active
  let N := neg d p active
  let r := radius d p active
  let t := (9/4:ℚ)*r
  let b := reflect d p active
  let z : PrefixWords.State := (x,1,encode S,encode μ,encode Q,encode N)
  have hz : PrefixWords.output x = z := PrefixWords.output_exact C d p active h.prefixFit
  change (FinishWords.output (PrefixWords.output x)).1 = _ ∧ _
  rw [show output x = FinishWords.output (PrefixWords.output x) from rfl,hz]
  by_cases hQ : Q ≤ 0
  · have hzero : FinishWords.zeroEnergy z := (ThresholdWords.wordLe_exact Q 0).mpr hQ
    have he : energySum d p (center d p active) active ≤ 0 := hQ
    rw [FinishWords.output,if_pos hzero]
    simp only [chosen,he,if_true]
    change (x,1,(0,[]),active.length,(List.range active.length).map (Coordinates.read (active.map Fin.val))).1 = _ ∧ _
    have hread := FlatRuns.read_range (active.map Fin.val)
    rw [List.length_map] at hread
    simp [FinishWords.zeroCut,z,x,selected,hread,MomentWords.source]
  · have hzero : ¬ FinishWords.zeroEnergy z := fun hh => hQ ((ThresholdWords.wordLe_exact Q 0).mp hh)
    have he : ¬ energySum d p (center d p active) active ≤ 0 := hQ
    have hS : Guard.within C (encode S) := by simpa using (h.prefixFit.momentPrefix active.length le_rfl).1
    have hQw : Guard.within C (encode Q) := by simpa [Q,total] using (h.prefixFit.energyPrefix active.length le_rfl).1
    have hp := ParameterWords.params_exact C S Q N hS hQw h.two h.nine h.nineQuarter
      h.halfEnergy h.halfMass h.denominator h.rad h.threshold
    have hb : (if Q/2 ≤ N then 0 else 1) = (if b then 1 else 0) := by
      by_cases hh : Q/2 ≤ N <;> simp [b,reflect,Q,N,hh]
    rw [hb] at hp
    have ht : (FinishWords.thresholdPrepare (FinishWords.parameter z)).1 =
        ThresholdWords.source C d p μ r t b active := by
      unfold FinishWords.parameter FinishWords.parameterPrepare FinishWords.thresholdPrepare
      change (C,(List.ofFn (encode ∘ d),List.ofFn (encode ∘ p),encode μ,
        (ParameterWords.params (ParameterWords.output (C,encode S,encode Q,encode N))).2.2.1,
        (ParameterWords.params (ParameterWords.output (C,encode S,encode Q,encode N))).2.2.2.1,
        (ParameterWords.params (ParameterWords.output (C,encode S,encode Q,encode N))).2.1),active.length,active.map Fin.val) = _
      rw [hp]
      rfl
    have ht' : (FinishWords.thresholdPrepare (FinishWords.parameter z)).2 = (1,encode (S/2)) := by
      unfold FinishWords.parameter FinishWords.parameterPrepare FinishWords.thresholdPrepare
      change (min 1 (ParameterWords.params (ParameterWords.output (C,encode S,encode Q,encode N))).1,
        (ParameterWords.params (ParameterWords.output (C,encode S,encode Q,encode N))).2.2.2.2) = _
      rw [hp]
      rfl
    have htp : FinishWords.thresholdPrepare (FinishWords.parameter z) =
        (ThresholdWords.source C d p μ r t b active,1,encode (S/2)) := Prod.ext ht ht'
    have ha : (FinishWords.assemblePrepare (FinishWords.threshold (FinishWords.parameter z))).1 =
        ThresholdAssemble.source C d p μ r t (S/2) b active := by
      unfold FinishWords.threshold FinishWords.assemblePrepare
      rw [htp]
      change (C,active.length,active.map Fin.val,(ThresholdWords.build (ThresholdWords.source C d p μ r t b active)).2.2,encode (S/2)) = _
      rw [ThresholdWords.rows_exact C d p μ r t b active h.prefixFit.projection h.prefixFit.mean h.prefixFit.centered h.prefixFit.square]
      rfl
    have hsaved : (FinishWords.assemblePrepare (FinishWords.threshold (FinishWords.parameter z))).2 =
        ((List.ofFn (encode ∘ d),List.ofFn (encode ∘ p)),1) := by
      unfold FinishWords.threshold FinishWords.assemblePrepare
      rw [htp]
      rfl
    have hc := ThresholdAssemble.output_exact C d p μ r t (S/2) b active h.prefixFit.weight h.nearPrefix
    rw [FinishWords.output,if_neg hzero]
    have hpair : FinishWords.assemblePrepare (FinishWords.threshold (FinishWords.parameter z)) =
        (ThresholdAssemble.source C d p μ r t (S/2) b active,((List.ofFn (encode ∘ d),List.ofFn (encode ∘ p)),1)) :=
      Prod.ext ha hsaved
    unfold FinishWords.positive FinishWords.assembled
    rw [hpair]
    simp only [FinishWords.assembleFinish]
    have hkeep : (ThresholdAssemble.output (ThresholdAssemble.source C d p μ r t (S/2) b active)).1.1.1 =
        ThresholdAssemble.source C d p μ r t (S/2) b active := rfl
    rw [hkeep,hc]
    simp only [chosen,he,if_false]
    simp [S,Q,N,μ,r,t,b,total,neg,radius,reflect,x,selected,Radix.padded,ThresholdAssemble.source,MomentWords.source]

-- Sketch: The exact rational evaluation is the same ordered
-- cut list. Read only the allocated prefixes of the checked
-- physical output, including the zero-energy case.
theorem eval_exact (C : Nat) (d p : Fin n → ℚ) (active : List (Fin n)) (h : Fits C d p active) :
    ∃ cut, evalRat (select d p active) = some cut ∧
      let y := output (MomentWords.source C d p active)
      y.2.1 = 1 ∧ selected y.2.2.1 = cut.left.map Fin.val ∧ selected y.2.2.2 = cut.right.map Fin.val :=
  ⟨chosen d p active,select_eval d p active,(output_exact C d p active h).2⟩

end BlockFlow.Impl.CMGSelector.SelectWords
