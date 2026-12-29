import Engine.FixedGridLayoutBounds

/-!
# Certified live-word invariant for the complete finite controller

The immutable environment fits the original machine cap. The raw
stored state uses the unconditional coordinate, cache, norm and heap
bounds proved for every selected transition. The physical row-buffer
widths are included when returning to the loop layout. The loop's
internal temporary allocations and scalar arithmetic are still
checked independently by the normal machine compiler.
-/

namespace Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR

private theorem szFst {A B : Type} [Layout A] [Layout B] {m : Nat} {x : A×B}
    (h : SizeOK m x) : SizeOK m x.1 := (SizeOK.pair_iff.mp h).1

private theorem szSnd {A B : Type} [Layout A] [Layout B] {m : Nat} {x : A×B}
    (h : SizeOK m x) : SizeOK m x.2 := (SizeOK.pair_iff.mp h).2

def invariantCoordinateCap (m : Nat) : Nat := 4*(m+1)^3

private theorem twice_le_coordinateCap (m : Nat) : 2*m ≤ invariantCoordinateCap m := by
  have hm : m+1 ≤ (m+1)^3 := by
    simpa using Nat.pow_le_pow_right (show 1 ≤ m+1 by omega) (show 1 ≤ 3 by decide)
  unfold invariantCoordinateCap
  nlinarith

private theorem invariant_controls_le {m : Nat} {p : Params} (h : SizeOK m p) :
    p.1 ≤ 2*m ∧ priceNumeratorBound p ≤ invariantCoordinateCap m ∧
      responseNumeratorBound p ≤ invariantCoordinateCap m := by
  have hn : p.1 ≤ m := (SizeOK.nat_iff.mp (szFst h)).le
  have hp : p.2.2.1 ≤ m :=
    (SizeOK.nat_iff.mp (szFst (szSnd (szSnd h)))).le
  have hc : p.2.2.2.2.2.1 ≤ m :=
    (SizeOK.nat_iff.mp (szFst (szSnd (szSnd (szSnd (szSnd (szSnd h))))))).le
  have hnm : p.1 ≤ m+1 := by omega
  have hpm : p.2.2.1 ≤ m+1 := by omega
  have hcm : p.2.2.2.2.2.1 ≤ m+1 := by omega
  have hm : (m+1)^2 ≤ (m+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨by omega,?_,?_⟩
  · unfold priceNumeratorBound invariantCoordinateCap
    calc
      _ ≤ 2*(m+1)*(m+1) := by gcongr
      _ ≤ _ := by nlinarith
  · unfold responseNumeratorBound invariantCoordinateCap
    calc
      _ ≤ 2*(m+1)*(m+1)*(m+1)+(m+1)*(m+1) := by gcongr
      _ ≤ _ := by nlinarith

/-- The actual live cap includes the counter, immutable layout,
packed-record widths and every mutable word. -/
def flatInvariantCap (m i : Nat) : Nat :=
  let C := 2*m
  let P := invariantCoordinateCap m
  5*m+(m+i)+P+cacheAt C P C i+normAt C P m i+heapAt C P C m i+1

def flatInvariantEnvelope : Envelope where
  eval := flatInvariantCap
  mono := by
    intro m n i j hm hn
    simp only [flatInvariantCap,invariantCoordinateCap,cacheAt,normAt,heapAt,cacheAllowance,leafAllowance]
    gcongr
  covers m i := by unfold flatInvariantCap; dsimp only; omega
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    letI : Growth (fun x => invariantCoordinateCap (f x)) := by
      unfold invariantCoordinateCap
      infer_instance
    letI : Growth (fun x => cacheAt (2*f x) (invariantCoordinateCap (f x)) (2*f x) (g x)) := by
      unfold cacheAt cacheAllowance
      infer_instance
    letI : Growth (fun x => normAt (2*f x) (invariantCoordinateCap (f x)) (f x) (g x)) := by
      unfold normAt
      infer_instance
    letI : Growth (fun x => heapAt (2*f x) (invariantCoordinateCap (f x)) (2*f x) (f x) (g x)) := by
      unfold heapAt leafAllowance
      infer_instance
    unfold flatInvariantCap
    dsimp only
    infer_instance

structure FlatInvariant (m i : Nat) (z : FlatLoopState) : Prop where
  env : SizeOK m z.1.1
  index : z.2 ≤ m+i
  lengths : lengthsWithin m z.1.2
  live : LiveWithin (invariantCoordinateCap m)
    (cacheAt (2*m) (invariantCoordinateCap m) (2*m) i)
    (normAt (2*m) (invariantCoordinateCap m) m i)
    (heapAt (2*m) (invariantCoordinateCap m) (2*m) m i) z.1.2

private theorem invariant_start {m : Nat} {z : FlatLoopState} (hz : SizeOK m z) :
    FlatInvariant m 0 z := by
  have henv := szFst (szFst hz)
  have hstate := szSnd (szFst hz)
  have hindex := SizeOK.nat_iff.mp (szSnd hz)
  have hlive := liveWithin_of_size hstate
  exact ⟨henv,hindex.le,lengthsWithin_of_size hstate,by
    simpa [cacheAt,normAt,heapAt] using
      hlive.widen (twice_le_coordinateCap m) le_rfl le_rfl le_rfl⟩

private theorem invariant_step {m i : Nat} {z : FlatLoopState} (h : FlatInvariant m i z) :
    FlatInvariant m (i+1) (flatLoopNext z) := by
  let C := 2*m
  let P := invariantCoordinateCap m
  let e := z.1.1.2.2
  let s := z.1.2
  let x := drawAt z.1.1.2.1 z.2
  have he := szSnd (szSnd h.env)
  have hs := staticWithin_of_size (szFst he)
  have hp := invariant_controls_le (szFst (szSnd he))
  have hlive := tick_live (e := e) (s := s) hs h.live hp.1 hp.2.1 hp.2.2 x
  have hc : cacheAt C P C i+cacheAllowance C P = cacheAt C P C (i+1) := by
    unfold cacheAt
    ring
  have hn : normAt C P m i+(C+1)*P = normAt C P m (i+1) := by
    unfold normAt
    ring
  change LiveWithin P (cacheAt C P C i+cacheAllowance C P)
    (normAt C P m i+(C+1)*P)
    (heapAt C P C m i+2*(C+1)*leafAllowance C P (cacheAt C P C i+cacheAllowance C P))
    (tick e s x) at hlive
  rw [hc,hn] at hlive
  have hheap : heapAt C P C m i+2*(C+1)*leafAllowance C P (cacheAt C P C (i+1)) ≤
      heapAt C P C m (i+1) := by
    have hc' := cacheAt_mono C P C (Nat.le_succ i)
    have hleaf : leafAllowance C P (cacheAt C P C i) ≤
        leafAllowance C P (cacheAt C P C (i+1)) := by unfold leafAllowance; gcongr
    unfold heapAt
    calc
      _ ≤ m+i*(2*(C+1)*leafAllowance C P (cacheAt C P C (i+1)))+
          2*(C+1)*leafAllowance C P (cacheAt C P C (i+1)) := by gcongr
      _ = _ := by ring
  refine ⟨h.env,?_,?_,hlive.widen le_rfl le_rfl le_rfl hheap⟩
  · change z.2+1 ≤ m+(i+1)
    exact Nat.add_le_add_right h.index 1
  · change lengthsWithin m (tick e s x)
    exact (lengthsWithin_eq (tick_lengths e s x)).mpr h.lengths

private theorem invariant_fits {m i : Nat} {z : FlatLoopState} (h : FlatInvariant m i z) :
    SizeOK (flatInvariantCap m i) z := by
  let M := flatInvariantCap m i
  let C := 2*m
  let P := invariantCoordinateCap m
  have hM : M = 5*m+(m+i)+P+cacheAt C P C i+normAt C P m i+heapAt C P C m i+1 := rfl
  have hp : P < M := by omega
  have hA : cacheAt C P C i < M := by omega
  have hL : normAt C P m i < M := by omega
  have hH : heapAt C P C m i < M := by omega
  have hs : 5*m < M := by omega
  have hindex : z.2 < M := by
    have hidx := h.index
    omega
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨h.env.widen (by omega),
    liveWithin_size h.live h.lengths hp hA hL hH hs⟩,SizeOK.nat_iff.mpr hindex⟩

/-- This explicit invariant applies to every run of the deterministic
mathematical call, before expansion into the finite machine program. -/
def flatLoopBound : IterationBound flatLoopBody where
  cap := flatInvariantEnvelope
  inv := FlatInvariant
  start := invariant_start
  step := by
    intro m i z y k hz hr
    obtain ⟨rfl,rfl⟩ := hr
    exact invariant_step hz
  fits _ := invariant_fits

end Engine.FixedGrid.Storage
