import Engine.Library.ShortcutPruneWords
import BlockFlow.Impl.Shortcut.StoreWordsRep
import BlockFlow.Impl.Shortcut.Embed
import BlockFlow.Gen.Shortcut.GreedyPrune
import Engine.Library.HeapWordsArena

/-! The physical terminal-slot traversal preserves the exact
newest-first record sequence and applies greedy pruning on
its product grid. It retains zero-valued output records,
including those whose source target has already been met. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut
open Engine.Library

variable {n : Nat}

noncomputable def remainder (D : Nat) (xs : List Nat) : Fin n → ℝ :=
  fun v => ((Coordinates.read xs v.val : Nat) : ℝ)/D

-- Sketch: Greedy pruning over concatenated lists threads
-- exactly the remaining-target function of its first scan.
theorem greedy_append (r : Fin n → ℝ) (a b : List (Arc (Fin n))) :
    greedyPrune r (a++b) = greedyPrune r a ++ greedyPrune (a.foldl greedyRemaining r) b := by
  induction a generalizing r with
  | nil => rfl
  | cons e es ih => simp [greedyPrune,ih]

-- Sketch: Lifting a raw record numerator to the product
-- grid preserves its real amount. Taking a natural minimum
-- is therefore the same as the real greedy record amount.
theorem prune_amount {D F : Nat} (hD : 0 < D) (hF : 0 < F) (a b : Nat) :
    ((min (F*a) b : Nat) : ℝ)/(D*F:Nat) = min ((b:ℝ)/(D*F:Nat)) ((a:ℝ)/D) := by
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have hF' : (0:ℝ)<F := by exact_mod_cast hF
  rw [Nat.cast_min,div_eq_mul_inv,min_mul_of_nonneg _ _ (by positivity),min_comm]
  congr 1
  push_cast
  field_simp

-- Sketch: Updating exactly one residual numerator commutes
-- with pointwise division on the fixed product grid.
theorem remainder_set (D : Nat) (xs : List Nat) (hxs : xs.length = n) (v : Fin n) (q : Nat)
    (hq : q ≤ Coordinates.read xs v.val) :
    remainder D (xs.set v.val (Coordinates.read xs v.val-q)) =
      Function.update (remainder D xs) v (remainder D xs v - (q:ℝ)/D) := by
  funext w
  unfold remainder
  change (Coordinates.vector n (xs.set v.val (Coordinates.read xs v.val-q)) w : ℝ)/D = _
  rw [Coordinates.vector_set hxs]
  by_cases he : w = v
  · subst w; simp [Function.update_self,Nat.cast_sub hq,sub_div]
  · simp [he,Function.update_of_ne he,Coordinates.vector]

structure PruneRep (D : Nat) (z : ShortcutPruneWords.Acc) (r : Fin n → ℝ) (es : List (Arc (Fin n))) : Prop where
  residualLength : z.1.length = n
  residual : remainder D z.1 = r
  room : z.2.1 ≤ z.2.2.length
  records : List.Forall₂ (ArcRep D (Function.Embedding.refl (Fin n))) (z.2.2.take z.2.1) es

-- Sketch: On a live terminal slot, subtracting the two
-- copy-block offsets gives the exact original endpoint IDs.
-- The natural greedy minimum and residual update commute
-- with the real scan, and one new output occurrence is appended.
theorem prune_live_step {x : ShortcutPruneWords.Input} {z : ShortcutPruneWords.Acc} {r : Fin n → ℝ} {es : List (Arc (Fin n))}
    (hn : ShortcutPruneWords.vertices x = n) (hD : 0 < ShortcutPruneWords.rawGrid x)
    (hF : 0 < ShortcutPruneWords.targetGrid x)
    (h : PruneRep (ShortcutPruneWords.grid x) z r es) {i : Nat} {a : Arc (TerminalVertex n)}
    (hr : (slot (ShortcutPruneWords.store x) (used (ShortcutPruneWords.store x)-i)).1 = 1)
    (ha : ArcRep (ShortcutPruneWords.rawGrid x) (BlockFlow.Impl.Shortcut.terminalIndex n)
      (slot (ShortcutPruneWords.store x) (used (ShortcutPruneWords.store x)-i)).2.1 a)
    {u v : Fin n} (hu : a.tail = .source u) (hv : a.head = .sink v) (hcap : z.2.1 < z.2.2.length) :
    PruneRep (ShortcutPruneWords.grid x) (ShortcutPruneWords.step x z i) (greedyRemaining r (projectArc a))
      (es++[greedyRecord r (projectArc a)]) := by
  let q := slot (ShortcutPruneWords.store x) (used (ShortcutPruneWords.store x)-i)
  have hut : tail q.2.1 = n+u.val := by simpa [q,hu,BlockFlow.Impl.Shortcut.terminalIndex] using ha.1
  have huh : head q.2.1 = 2*n+v.val := by simpa [q,hv,BlockFlow.Impl.Shortcut.terminalIndex] using ha.2.1
  have hpu : (projectArc a).tail = u := by simp [projectArc,hu,TerminalVertex.position]
  have hpv : (projectArc a).head = v := by simp [projectArc,hv,TerminalVertex.position]
  let b := Coordinates.read z.1 u.val
  let j := min (ShortcutPruneWords.targetGrid x * amount q.2.1) b
  have hq : j ≤ b := min_le_right _ _
  have hvalue : (j:ℝ)/ShortcutPruneWords.grid x = (greedyRecord r (projectArc a)).amount := by
    unfold j ShortcutPruneWords.grid greedyRecord
    rw [prune_amount hD hF,ha.2.2,hpu,← h.residual]
    rfl
  have hs : ShortcutPruneWords.step x z i = (z.1.set u.val (b-j),z.2.1+1,z.2.2.set z.2.1 (u.val,v.val,j)) := by
    unfold ShortcutPruneWords.step
    dsimp only
    rw [if_pos hr]
    have hu' : tail q.2.1-ShortcutPruneWords.vertices x = u.val := by rw [hut,hn]; omega
    have hv' : head q.2.1-2*ShortcutPruneWords.vertices x = v.val := by rw [huh,hn]; omega
    change (z.1.set (tail q.2.1-ShortcutPruneWords.vertices x) _,_,_) = _
    rw [hu',hv']
  rw [hs]
  refine ⟨by simpa using h.residualLength,?_,by simpa using hcap,?_⟩
  · change remainder (ShortcutPruneWords.grid x) (z.1.set u.val (b-j)) = _
    rw [remainder_set _ _ h.residualLength u j hq,h.residual,hvalue]
    simp [greedyRemaining,hpu]
  · change List.Forall₂ _ ((z.2.2.set z.2.1 (u.val,v.val,j)).take (z.2.1+1)) _
    rw [HeapWords.take_set_succ _ _ _ hcap]
    exact List.rel_append h.records (.cons ⟨by simp [greedyRecord,hpu,tail],by simp [greedyRecord,hpv,head],hvalue⟩ .nil)

end BlockFlow.Impl.Shortcut.StoreWords
