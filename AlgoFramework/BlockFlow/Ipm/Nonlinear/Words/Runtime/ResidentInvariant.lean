import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentTickBound
import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentLoopSource

/-! # Polynomial live-word invariant for resident block trials

The invariant tracks the immutable input and tape, bounded primal and
price words, linear cache/norm drift, and quadratic heap drift.
It starts on every raw state fitting the initial cap, including
malformed states. Only the bounded-response contract is required. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Resident
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo
open ResidentSize

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000

def coordCap (m : Nat) := invariantCoordinateCap m

def cacheCap (m i : Nat) :=
  2*m+i*cacheIncrement (2*m) (coordCap m)

def normCap (m i : Nat) :=
  m+i*((4*m+1)*coordCap m)

def heapCap (m i : Nat) :=
  m+i*((4*m+1)*blockLeafCap (2*m) (coordCap m) (cacheCap m i))

def retainedCap (m i : Nat) :=
  5*m+(m+i)+2+coordCap m+cacheCap m i+normCap m i+heapCap m i+1

def retainedEnvelope : Envelope where
  eval := retainedCap
  mono := by
    intro m n i j hm hn
    simp only [retainedCap,heapCap,cacheCap,normCap,coordCap,
      invariantCoordinateCap,cacheIncrement,blockLeafCap,leafAllowance]
    gcongr
  covers m i := by unfold retainedCap; omega
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    letI : Growth (fun x => coordCap (f x)) := by
      unfold coordCap invariantCoordinateCap
      infer_instance
    letI : Growth (fun x => cacheCap (f x) (g x)) := by
      unfold cacheCap cacheIncrement
      infer_instance
    letI : Growth (fun x => normCap (f x) (g x)) := by
      unfold normCap
      infer_instance
    letI : Growth (fun x => heapCap (f x) (g x)) := by
      unfold heapCap blockLeafCap leafAllowance
      infer_instance
    unfold retainedCap
    infer_instance

structure RawInvariant (m i : Nat) (x : State) : Prop where
  fixed : SizeOK m x.1
  tape : SizeOK m x.2.2.2
  cursor : Resident.cursor x ≤ m+i
  fuel : Resident.fuel x ≤ m
  status : Resident.status x ≤ m+2
  horizon : Resident.horizon x ≤ m
  lengths : lengthsWithin m x.2.2.1
  live : LiveWithin (coordCap m) (cacheCap m i) (normCap m i) (heapCap m i) x.2.2.1

private theorem sf {A B : Type} [MachineKit.Control.Layout A] [MachineKit.Control.Layout B]
    {m : Nat} {x : A×B} (h : SizeOK m x) : SizeOK m x.1 := (SizeOK.pair_iff.mp h).1
private theorem ss {A B : Type} [MachineKit.Control.Layout A] [MachineKit.Control.Layout B]
    {m : Nat} {x : A×B} (h : SizeOK m x) : SizeOK m x.2 := (SizeOK.pair_iff.mp h).2
private theorem sn {m x : Nat} (h : SizeOK m x) : x ≤ m :=
  (SizeOK.nat_iff.mp h).le

theorem invariant_start {m : Nat} {x : State} (h : SizeOK m x) :
    RawInvariant m 0 x := by
  have hf := sf h
  have ht := ss (ss (ss h))
  have hz := sf (ss (ss h))
  have hc := sf (ss h)
  have hi := sn (sf hc)
  have hb := sn (sf (ss hc))
  have hs := sn (sf (ss (ss hc)))
  have hh := sn (ss (ss (ss hc)))
  refine ⟨hf,ht,by simpa [cursor] using hi,hb,?_,hh,lengthsWithin_of_size hz,?_⟩
  · exact hs.trans (Nat.le_add_right _ _)
  · simpa [coordCap,cacheCap,normCap,heapCap] using
      (liveWithin_of_size hz).widen (coordinate_cap m) le_rfl le_rfl le_rfl

private theorem active_status_le {f : Answer.Provider} (x : State) :
    Resident.status (activeStep f x) ≤ 2 := by
  have he := congrArg Prod.snd (active_selected (f:=f) x)
  change Resident.status (activeStep f x)=terminal (select (request x)) at he
  rw [he]
  unfold terminal
  split <;> [decide; split <;> decide]

theorem invariant_step {f : Answer.Provider} (hf : AnswerWithin f)
    {m i : Nat} {x : State} (h : RawInvariant m i x) (hx : more x) :
    RawInvariant m (i+1) (activeStep f x) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [active_fixed]; exact h.fixed
  · rw [active_tape]; exact h.tape
  · rw [active_cursor]; have he := h.cursor; omega
  · exact (active_fuel x).trans h.fuel
  · exact (active_status_le x).trans (by omega)
  · rw [active_horizon]; exact h.horizon
  · exact (lengthsWithin_eq (active_lengths x)).mpr h.lengths
  · have he := active_live hf h.fixed h.live hx
    change LiveWithin (coordCap m) (cacheCap m i+cacheIncrement (2*m) (coordCap m))
      (normCap m i+(2*(2*m)+1)*coordCap m)
      (heapCap m i+(2*(2*m)+1)*blockLeafCap (2*m) (coordCap m)
        (cacheCap m i+cacheIncrement (2*m) (coordCap m)))
      (activeStep f x).2.2.1 at he
    have hc : cacheCap m i+cacheIncrement (2*m) (coordCap m)=cacheCap m (i+1) := by
      unfold cacheCap
      ring
    have hn : normCap m i+(2*(2*m)+1)*coordCap m=normCap m (i+1) := by
      unfold normCap
      ring
    rw [hc,hn] at he
    have hcache : cacheCap m i ≤ cacheCap m (i+1) := by rw [← hc]; omega
    have hW : blockLeafCap (2*m) (coordCap m) (cacheCap m i) ≤
        blockLeafCap (2*m) (coordCap m) (cacheCap m (i+1)) := by
      unfold blockLeafCap leafAllowance
      gcongr
    have hheap : heapCap m i+(2*(2*m)+1)*blockLeafCap (2*m) (coordCap m) (cacheCap m (i+1)) ≤ heapCap m (i+1) := by
      unfold heapCap
      calc
        _  ≤  m+i*((4*m+1)*blockLeafCap (2*m) (coordCap m) (cacheCap m (i+1)))+
          (2*(2*m)+1)*blockLeafCap (2*m) (coordCap m) (cacheCap m (i+1)) := by gcongr
        _ = _ := by ring
    exact he.widen le_rfl le_rfl le_rfl hheap

theorem invariant_fits {m i : Nat} {x : State} (h : RawInvariant m i x) :
    SizeOK (retainedCap m i) x := by
  let M := retainedCap m i
  have hM : M=5*m+(m+i)+2+coordCap m+cacheCap m i+normCap m i+heapCap m i+1 := rfl
  have hm : m ≤ M := by omega
  have hp : coordCap m<M := by omega
  have ha : cacheCap m i<M := by omega
  have hl : normCap m i<M := by omega
  have hh : heapCap m i<M := by omega
  have hlen : 5*m<M := by omega
  have hctrl : SizeOK M x.2.1 := by
    refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ?_,SizeOK.pair_iff.mpr
      ⟨SizeOK.nat_iff.mpr ?_,SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ?_,SizeOK.nat_iff.mpr ?_⟩⟩⟩
    · have he := h.cursor
      change cursor x<M
      omega
    · have he := h.fuel
      change fuel x<M
      omega
    · have he := h.status
      change status x<M
      omega
    · have he := h.horizon
      change horizon x<M
      omega
  exact SizeOK.pair_iff.mpr ⟨h.fixed.widen hm,SizeOK.pair_iff.mpr
    ⟨hctrl,SizeOK.pair_iff.mpr
      ⟨liveWithin_size h.live h.lengths hp ha hl hh hlen,h.tape.widen hm⟩⟩⟩

/-- The physical compiler can use one common polynomial cap through
the whole resident loop, for every bounded-answer implementation. -/
def iterationBound {f : Answer.Provider} (provider : VerifiedRegion (fun s : Selected => (s,f s)))
    (hf : AnswerWithin f) : IterationBound (Loop.body provider) where
  cap := retainedEnvelope
  inv := RawInvariant
  start := invariant_start
  step := by
    intro m i x y j hx hr
    obtain ⟨hm,rfl⟩ := Loop.body_eq provider hr
    exact invariant_step hf hx hm
  fits _ := invariant_fits

end BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Resident
