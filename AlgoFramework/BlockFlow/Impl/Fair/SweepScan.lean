import BlockFlow.Impl.Fair.SweepWords

/-!
# Matching the first negative prefix

Once a group boundary fires, the source method returns early.
The physical scan keeps the same marks while visiting the suffix.
-/

namespace BlockFlow.Impl.Fair.SweepWords

open Engine Engine.RationalWords Engine.FixedGrid BlockFlow.Spec BlockFlow.Gen

variable {n w D : ℕ} (p err : Fin n → ℚ)

def decode (y : Option (Vector Bool n)) (s : PrefixScan.State) : Prop :=
  match y with
  | none => s.1 = 0
  | some b => s.1 ≠ 0 ∧ s.2.2 = marks b

def visit (p err : Fin n → ℚ) (w D : ℕ) (xs : List (Fin n))
    (b : Vector Bool n) (a : Parts) :=
  (records p err w D xs).foldl PrefixScan.step (0,a,marks b)

theorem visit_cons (i : Fin n) (xs : List (Fin n)) (b : Vector Bool n) (a : Parts)
    (g : Bool) (hg : PrefixScan.gap (RationalOrder.table p w) i.val (xs.map Fin.val) =
      if g then 1 else 0) :
    let u := FixedGrid.add a ((column err D).getD i.val (0,0))
    visit p err w D (i :: xs) b a =
      (records p err w D xs).foldl PrefixScan.step
        (if u.1 < u.2 then (if g then 1 else 0) else 0,u,marks (b.set i.val true)) := by
  simp only [visit, records, List.map_cons, PrefixScan.items_cons, List.foldl_cons,
    PrefixScan.step, hg, if_true, Nat.zero_max, marks_set]

-- Sketch: The positive denominator preserves the sign of the
-- accumulator, including at exactly zero.
theorem sign {q : ℚ} {s : Parts} (hd : 0 < D) (hs : raw s = (D : ℝ) * q) :
    s.1 < s.2 ↔ ¬ 0 ≤ q := by
  have hD : 0 < (D : ℝ) := by exact_mod_cast hd
  rw [not_le]
  calc
    s.1 < s.2 ↔ raw s < 0 := by simp [raw, sub_neg]
    _ ↔ (q : ℝ) < 0 := by rw [hs]; constructor <;> intro h <;> nlinarith
    _ ↔ q < 0 := by norm_cast

-- Sketch: Follow the source until a negative group end. After
-- that point the remaining writes leave the returned flags fixed.
theorem scan (hp : ∀ i, RatWidth w (p i)) (hd : 0 < D)
    (he : ∀ i, Denom D (err i)) (xs : List (Fin n)) (b : Vector Bool n)
    (a : Parts) (q : ℚ) (ha : raw a = (D : ℝ) * q) :
    ∃ y, evalRat (scanM p err 0 xs b q) = some y ∧ decode y (visit p err w D xs b a) := by
  induction xs generalizing b a q with
  | nil => exact ⟨none,rfl,rfl⟩
  | cons i xs ih =>
    let u := FixedGrid.add a ((column err D).getD i.val (0,0))
    have hu : raw u = (D : ℝ) * ((q + err i : ℚ) : ℝ) := by
      unfold u
      rw [raw_add,ha,lifted err he i,Rat.cast_add,mul_add]
    obtain ⟨g,hg,ht⟩ := gap p hp i xs
    have hh := ih (b.set i.val true) u (q + err i) hu
    rw [visit_cons p err i xs b a g ht,scanM]
    simp only [evalRat_bind,evalRat_ask,replyRat,Option.bind_some,hg]
    cases g
    · simpa only [Bool.false_eq_true,if_false,ite_self,visit,u] using hh
    · simp only [if_true,evalRat_bind,evalRat_ask,replyRat,Option.bind_some,decide_eq_true_eq]
      have hs := sign hd hu
      unfold u at hs
      by_cases h : 0 ≤ q + err i
      · simp only [if_pos h,if_neg (mt hs.mp (not_not.mpr h))]
        exact hh
      · simp only [if_neg h,if_pos (hs.mpr h)]
        exact ⟨some (b.set i.val true),rfl,PrefixScan.stopped _
          (1,u,marks (b.set i.val true)) (show (1:ℕ) ≠ 0 by decide)⟩

end BlockFlow.Impl.Fair.SweepWords
