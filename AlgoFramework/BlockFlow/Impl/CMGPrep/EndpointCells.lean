import Engine.RationalEndpointFold
import BlockFlow.Spec.GridScan
import BlockFlow.Impl.Finite.RationalService

/-! # Semantic endpoint cell updates

The physical scatter controller stores canonical words in a fixed
length table. A checked shared denominator and magnitude bound
suffice for a successful guarded addition or subtraction in that
table. The correspondence extends to either endpoint of a graph
edge and preserves the global success flag.
-/

namespace BlockFlow.Impl.CMGPrep.EndpointCells

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen

def get (xs : List ℚ) (i : Nat) : ℚ := (xs[i]?).getD 0

def changeValue (tag : Nat) (a b : ℚ) : ℚ := if tag = 2 then a-b else a+b

def update (xs : List ℚ) (i tag : Nat) (a : ℚ) : List ℚ :=
  xs.set i (changeValue tag (get xs i) a)

def Bounded (D M : Nat) (xs : List ℚ) : Prop := ∀ a ∈ xs, GridBound D M a

-- Sketch: The default zero also belongs to the declared grid.
theorem get_bound {xs : List ℚ} {D M : Nat} (h : Bounded D M xs) (i : Nat) :
    GridBound D M (get xs i) := by
  by_cases hi : i < xs.length
  · simpa [get,List.getElem?_eq_getElem hi] using h xs[i] (List.getElem_mem hi)
  · simp [get,List.getElem?_eq_none (Nat.le_of_not_gt hi),GridBound.zero]

-- Sketch: Both arithmetic branches use one same-grid operation.
theorem change_bound {D M N : Nat} {a b : ℚ} (ha : GridBound D M a)
    (hb : GridBound D N b) (tag : Nat) : GridBound D (M+N) (changeValue tag a b) := by
  unfold changeValue
  split
  · exact ha.sub hb
  · exact ha.add hb

theorem update_bound {xs : List ℚ} {D M N : Nat} (h : Bounded D M xs) (i tag : Nat)
    {a : ℚ} (ha : GridBound D N a) : Bounded D (M+N) (update xs i tag a) := by
  intro z hz
  rcases List.mem_or_eq_of_mem_set hz with hz | rfl
  · exact (h z hz).mono dvd_rfl (by omega)
  · exact change_bound (get_bound h i) ha tag

-- Sketch: Canonical encode commutes with total lookup; an absent
-- raw cell decodes to the canonical zero used at the source.
theorem read_encode (xs : List ℚ) (i : Nat) :
    ScatterFold.read (xs.map encode) i = encode (get xs i) := by
  unfold ScatterFold.read get
  rw [List.getElem?_map]
  cases xs[i]? <;> rfl

-- Sketch: The common-grid theorem bounds the encoded fields by
-- the same public natural cap used by the physical guard.
theorem within_grid {D M K : Nat} {a : ℚ} (ha : GridBound D M a)
    (hD : 0 < D) (hK : M ≤ K) : Guard.within (2^(gridWidth D K)) (encode a) :=
  Guard.within_of_fits (Finite.RationalService.width_fits
    (gridWidth_of (ha.mono dvd_rfl hK) hD)) le_rfl

-- Sketch: The scalar service implements both tags exactly, and
-- the old table, incoming value and replacement all fit the cap.
theorem guarded_update {D M N K tag : Nat} (hD : 0 < D) (hK : M+N ≤ K)
    (htag : tag = 1 ∨ tag = 2) (xs : List ℚ) (hxs : Bounded D M xs)
    (i : Nat) (a : ℚ) (ha : GridBound D N a) :
    Guard.run (2^(gridWidth D K),tag,ScatterFold.read (xs.map encode) i,encode a) =
      Service.scalar (encode (changeValue tag (get xs i) a)) := by
  rw [read_encode]
  have h₁ := within_grid (get_bound hxs i) hD (by omega : M ≤ K)
  have h₂ := within_grid ha hD (by omega : N ≤ K)
  have h₃ := within_grid (change_bound (get_bound hxs i) ha tag) hD hK
  have hrep : Service.reply (tag,encode (get xs i),encode a) =
      Service.scalar (encode (changeValue tag (get xs i) a)) := by
    rcases htag with rfl | rfl <;> simp [Service.reply,changeValue,add_encode,sub_encode]
  have hguard := Guard.run_exact
    (x := (2^(gridWidth D K),tag,encode (get xs i),encode a)) h₁ h₂
    (by rw [hrep]; exact h₃)
  exact hguard.trans hrep

-- Sketch: Accepting one scalar reply sets the same cell after
-- canonical encoding and leaves every other cell unchanged.
theorem accept_update {D M N K tag : Nat} (hD : 0 < D) (hK : M+N ≤ K)
    (htag : tag = 1 ∨ tag = 2) (xs : List ℚ) (hxs : Bounded D M xs)
    (i : Nat) (a : ℚ) (ha : GridBound D N a) :
    ScatterFold.accept (1,xs.map encode) i
      (Guard.run (2^(gridWidth D K),tag,ScatterFold.read (xs.map encode) i,encode a)) =
        (1,(update xs i tag a).map encode) := by
  rw [guarded_update hD hK htag xs hxs i a ha]
  simp [ScatterFold.accept,Service.scalar,update,List.map_set]

end BlockFlow.Impl.CMGPrep.EndpointCells
