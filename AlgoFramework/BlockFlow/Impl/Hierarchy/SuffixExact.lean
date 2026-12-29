import BlockFlow.Impl.Hierarchy.FrameWords
import BlockFlow.Impl.Hierarchy.Refinement
import BlockFlow.Impl.Hierarchy.SuffixMachine

/-! # Exact source family in the physical suffix accumulator -/

namespace BlockFlow.Impl.Hierarchy.SuffixWords

open Engine Engine.Library
variable {N : ℕ} (s : PrefixData N) (c : ℕ)

def input : Head := (s.length,N,c,FrameWords.data s)
def tabulate (r : Vector (Fin N) N) :=
  List.ofFn (fun v => (Method.readVector r v).val)

def payload (ds : List (LayerData N)) :=
  (ds.flatMap (fun d => d.partition.rows)).map (List.map Fin.val)

def state (k : ℕ) : State :=
  let z := (suffixPlan s k).value
  (tabulate z.ranks,(s.length-k,(input s c).2),Segments.encode (payload z.layers))

theorem zero : seed (input s c) = state s c 0 := by
  have h : List.replicate N 0 = tabulate (emptyRanks N) := by
    apply List.ext_getElem <;> simp [tabulate,emptyRanks,Method.readVector]
  exact congrArg (fun r => (r,input s c,([] : List Nat),([] : List Nat))) h

def sourceKey (k : ℕ) :=
  pairKey (Method.readVector (s.frame (s.length-(k+1)))) (suffixPlan s k).value.ranks

-- Sketch: Recover both coordinates before pairing. The old
-- frame obeys its label cap and the previous ranks are finite.
theorem key_eq (hc : FrameWords.Bounded c s) {k : ℕ} (hk : k < s.length) :
    key (state s c k) = sourceKey s k := by
  funext v
  let u : Fin N := v
  have hi : s.length-(k+1) < s.length := by omega
  have h₁ : labelAt (state s c k) v.val =
      Method.readVector (s.frame (s.length-(k+1))) u := by
    change min c (Coordinates.read (FrameWords.data s) (((s.length-k)-1)*N+u.val)) = _
    rw [Nat.sub_sub,FrameWords.read s hi,min_eq_right (hc _ hi u)]
  have h₂ : rankAt (state s c k) v.val =
      (Method.readVector (suffixPlan s k).value.ranks u).val := by
    change min N (Coordinates.read (tabulate (suffixPlan s k).value.ranks) u.val) = _
    simp [tabulate,Coordinates.read]
  exact congrArg₂ Nat.pair h₁ h₂

theorem advance (hc : FrameWords.Bounded c s) {k : ℕ} (hk : k < s.length) :
    step (state s c k) = state s c (k+1) := by
  rw [step_eq,records,current,add,key_eq s c hc hk]
  change (_, (s.length-k-1,(input s c).2),
    JoinSegments.output (Segments.encode _,Segments.encode (payload (suffixPlan s k).value.layers))) = _
  rw [JoinSegments.exact_output,Nat.sub_sub]
  simp only [state,suffixPlan,Charged.thenDo_value,Charged.pay_value,payload,
    List.flatMap_cons,List.map_append]
  rfl

-- Sketch: In a run from k through k+r the table gains
-- exactly the r missing layers in forward order.
theorem run (hc : FrameWords.Bounded c s) (r k : ℕ) (h : k+r = s.length) :
    Countdown.run Loop.flag step r (state s c k) = state s c s.length := by
  induction r generalizing k with
  | zero => simp only [Nat.add_zero] at h; rw [h,Countdown.run]
  | succ r ih =>
    rw [Countdown.run,if_pos (show Loop.flag _ = 0 from rfl),advance s c hc (by omega)]
    exact ih (k+1) (by omega)

def familyTable := Segments.encode ((refinementDataPlan s).value.rows.map (List.map Fin.val))

theorem exact_output (hc : FrameWords.Bounded c s) :
    materialize (input s c) = (input s c,familyTable s) := by
  have hr : Loop.output (seed (input s c)) = state s c s.length := by
    change Countdown.run Loop.flag step s.length (seed (input s c)) = _
    rw [zero,run s c hc _ _ (Nat.zero_add _)]
  unfold materialize
  rw [hr]
  rfl

end BlockFlow.Impl.Hierarchy.SuffixWords
