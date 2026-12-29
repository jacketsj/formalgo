import BlockFlow.Impl.Hierarchy.DriverShape
import MachineKit.IterationBound

/-! # Live storage for the outer sequence of graph levels

The public graph dimensions, signed tape and control words
keep their initial bound. Only the prefix history, frame count
and cursor grow. Bound these by an additive allowance per step.
-/

namespace BlockFlow.Impl.Hierarchy.DriverWords
open Engine MachineKit.Control CMGGame.LocalSetupWords

def increment (m : Nat) := 1 + m + reserve m m m

structure Live (m k : Nat) (s : State) : Prop where
  fixed : SizeOK m (shared s)
  head : SizeOK m (header s)
  left : fuel s < m
  length : s.1.1 < m+k*increment m
  data : SizeOK (m+k*increment m) (history s)
  index : cursor s < m+k*increment m

variable {m k : Nat} {s : State}

theorem Live.start (h : SizeOK m s) : Live m 0 s := by
  obtain ⟨hh,hr⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hl,hh⟩ := SizeOK.pair_iff.mp hh
  obtain ⟨hn,hh⟩ := SizeOK.pair_iff.mp hh
  obtain ⟨hc,hf⟩ := SizeOK.pair_iff.mp hh
  obtain ⟨hk,hr⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨ha,hr⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨hg,hr⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨ht,hi⟩ := SizeOK.pair_iff.mp hr
  refine ⟨SizeOK.pair_iff.mpr ⟨ha,SizeOK.pair_iff.mpr ⟨hg,ht⟩⟩,
    SizeOK.pair_iff.mpr ⟨hn,hc⟩,SizeOK.nat_iff.mp hk,?_,?_,?_⟩
  · simpa only [Nat.zero_mul,Nat.add_zero] using SizeOK.nat_iff.mp hl
  · simpa only [Nat.zero_mul,Nat.add_zero,history] using hf
  · simpa only [Nat.zero_mul,Nat.add_zero,cursor] using SizeOK.nat_iff.mp hi

theorem Live.limits (h : Live m k s) : n s < m ∧ T s.2.2.1 < m ∧
    depth s.2.2.1 < m ∧ cap s.2.2.1 < m := by
  obtain ⟨hc,hg⟩ := SizeOK.pair_iff.mp h.fixed
  have hn := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hg).1).1
  obtain ⟨ht,hc⟩ := SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hc).2
  obtain ⟨hd,hc⟩ := SizeOK.pair_iff.mp hc
  exact ⟨SizeOK.nat_iff.mp hn,SizeOK.nat_iff.mp ht,SizeOK.nat_iff.mp hd,
    SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hc).2).1⟩

-- Sketch: Use the preserved public parameters for the cost of
-- all appended cells and the entire per-level cursor movement.
theorem Live.next {call : Call} (hc : Keeps call) (h : Live m k s) :
    Live m (k+1) (step call s) := by
  obtain ⟨hn,ht,hd,hu⟩ := h.limits
  have hl : (labels call s).length = n s := (hc (invoke s).1).2.2.1
  have hb : ∀ v ∈ labels call s, v ≤ cap s.2.2.1 := (hc (invoke s).1).2.2.2.1
  have hm : m < increment m := by unfold increment; omega
  constructor
  · rw [shared_step hc]; exact h.fixed
  · rw [header,head_step]; exact h.head
  · exact (Nat.sub_le (fuel s) 1).trans_lt h.left
  · rw [head_step, Nat.succ_mul]
    change s.1.1+1 < _
    have := h.length
    omega
  · rw [history,head_step,Nat.succ_mul]
    change SizeOK _ (history s ++ labels call s)
    obtain ⟨hl₀,hb₀⟩ := SizeOK.list_iff.mp h.data
    apply SizeOK.list_iff.mpr
    constructor
    · rw [List.length_append,hl]; omega
    · intro v hv
      rcases List.mem_append.mp hv with hv|hv
      · have := hb₀ v hv; omega
      · have := hb v hv; omega
  · rw [Nat.succ_mul]
    have h₀ : reserve (n s) (depth s.2.2.1) (T s.2.2.1) ≤ reserve m m m := by
      unfold reserve
      gcongr
    have hb := advance_cursor hc s
    have hi := h.index
    unfold increment at *
    omega

theorem Live.fits (h : Live m k s) : SizeOK (m+k*increment m) s := by
  have he : m ≤ m+k*increment m := Nat.le_add_right _ _
  obtain ⟨hn,hc⟩ := SizeOK.pair_iff.mp (h.head.widen he)
  obtain ⟨ha,hr⟩ := SizeOK.pair_iff.mp (h.fixed.widen he)
  obtain ⟨hg,ht⟩ := SizeOK.pair_iff.mp hr
  refine SizeOK.pair_iff.mpr ⟨?_,SizeOK.pair_iff.mpr
    ⟨SizeOK.nat_iff.mpr (h.left.trans_le he),?_⟩⟩
  · exact SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr h.length,
      SizeOK.pair_iff.mpr ⟨hn,SizeOK.pair_iff.mpr ⟨hc,h.data⟩⟩⟩
  · exact SizeOK.pair_iff.mpr ⟨ha,SizeOK.pair_iff.mpr
      ⟨hg,SizeOK.pair_iff.mpr ⟨ht,SizeOK.nat_iff.mpr h.index⟩⟩⟩

def envelope : Envelope where
  eval m k := m+k*increment m
  mono := by
    intro m n k j hm hk
    unfold increment reserve
    gcongr
  covers _ _ := Nat.le_add_right _ _
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    unfold increment reserve
    infer_instance

def bound {call : Call} (hc : Keeps call) (price : State → Nat) :
    IterationBound (Kernel.call (step call) price) where
  cap := envelope
  inv := Live
  start := Live.start
  step := by
    intro m k x y j h hr
    rw [hr.1]
    exact h.next hc
  fits := by intro m k x _ h; exact h.fits

end BlockFlow.Impl.Hierarchy.DriverWords
