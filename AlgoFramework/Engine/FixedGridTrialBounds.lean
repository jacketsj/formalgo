import Engine.FixedGridSelectedBounds
import Engine.FixedGridFlatTrialWork

/-!
# Polynomial live word envelope for the uncapped trial

The sparse coefficient table and scalar power caps are immutable.
Coordinate magnitudes remain bounded independently of tape length.
Cache and stopping-norm bounds grow at most linearly in the draw
count, and heap words grow at most quadratically. The result holds
on *every raw flat tape*, including malformed states. The proof
does not insert any extra caps or whole-storage visits into execution.
-/

namespace Engine.FixedGrid.Storage

theorem tick_live {e : TrialEnv} {s : Mutable} {C P A L H : Nat}
    (hs : StaticWithin C e.1) (hd : LiveWithin P A L H s)
    (hn : e.2.1.1 ≤ C) (hp : priceNumeratorBound e.2.1 ≤ P)
    (hr : responseNumeratorBound e.2.1 ≤ P) (x : Draw) :
    LiveWithin P (A+cacheAllowance C P) (L+(C+1)*P)
      (H+2*(C+1)*leafAllowance C P (A+cacheAllowance C P)) (tick e s x) := by
  unfold tick
  split
  · exact hd.widen le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · exact selectedStep_live hs hd hn hp hr

def cacheAt (C P A i : Nat) : Nat := A+i*cacheAllowance C P

def normAt (C P L i : Nat) : Nat := L+i*((C+1)*P)

def heapAt (C P A H i : Nat) : Nat :=
  H+i*(2*(C+1)*leafAllowance C P (cacheAt C P A i))

private theorem leafAllowance_mono (C P : Nat) {A B : Nat} (h : A ≤ B) :
    leafAllowance C P A ≤ leafAllowance C P B := by
  unfold leafAllowance
  gcongr

theorem cacheAt_mono (C P A : Nat) {i j : Nat} (h : i ≤ j) :
    cacheAt C P A i ≤ cacheAt C P A j := by
  unfold cacheAt
  gcongr

theorem heapAt_mono (C P A H : Nat) {i j : Nat} (h : i ≤ j) :
    heapAt C P A H i ≤ heapAt C P A H j := by
  unfold heapAt
  have hleaf := leafAllowance_mono C P (cacheAt_mono C P A h)
  gcongr

/-- The bound depends on supplied immutable caps and the number of
iterations actually taken. Neither tape length nor input metric is
an explicit value in the arithmetic transition itself. -/
theorem flatPrefix_live (x : FlatTrialInput) {C P A L H : Nat}
    (hs : StaticWithin C x.1.2.1) (hd : LiveWithin P A L H x.2)
    (hn : x.1.2.2.1.1 ≤ C) (hp : priceNumeratorBound x.1.2.2.1 ≤ P)
    (hr : responseNumeratorBound x.1.2.2.1 ≤ P) (i : Nat) :
    LiveWithin P (cacheAt C P A i) (normAt C P L i) (heapAt C P A H i) (flatPrefix x i) := by
  induction i with
  | zero => simpa [cacheAt,normAt,heapAt,flatPrefix] using hd
  | succ i ih =>
    have he := tick_live hs ih hn hp hr (drawAt x.1.1 i)
    have hc : cacheAt C P A i+cacheAllowance C P = cacheAt C P A (i+1) := by
      unfold cacheAt
      ring
    have hl : normAt C P L i+(C+1)*P = normAt C P L (i+1) := by
      unfold normAt
      ring
    rw [hc,hl] at he
    have hheap : heapAt C P A H i+2*(C+1)*leafAllowance C P (cacheAt C P A (i+1)) ≤
        heapAt C P A H (i+1) := by
      have hleaf := leafAllowance_mono C P (cacheAt_mono C P A (Nat.le_succ i))
      unfold heapAt
      calc
        _ ≤ H+i*(2*(C+1)*leafAllowance C P (cacheAt C P A (i+1)))+
            2*(C+1)*leafAllowance C P (cacheAt C P A (i+1)) := by gcongr
        _ = _ := by ring
    unfold flatPrefix
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact he.widen le_rfl le_rfl le_rfl hheap

theorem flatTrial_live (x : FlatTrialInput) {C P A L H : Nat}
    (hs : StaticWithin C x.1.2.1) (hd : LiveWithin P A L H x.2)
    (hn : x.1.2.2.1.1 ≤ C) (hp : priceNumeratorBound x.1.2.2.1 ≤ P)
    (hr : responseNumeratorBound x.1.2.2.1 ≤ P) :
    LiveWithin P (cacheAt C P A (x.1.1.length/2)) (normAt C P L (x.1.1.length/2))
      (heapAt C P A H (x.1.1.length/2)) (flatTrial x) :=
  flatPrefix_live x hs hd hn hp hr _

end Engine.FixedGrid.Storage
