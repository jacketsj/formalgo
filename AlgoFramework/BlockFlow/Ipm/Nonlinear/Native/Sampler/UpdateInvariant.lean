import BlockFlow.Ipm.Nonlinear.Native.Sampler.WriteNode

/-!
# Correctness invariant for the downward leaf-delta write

All levels strictly above the current level already represent
the updated leaf weights. Levels at or below the current level
still represent the old weights. One actual write changes the
unique enclosing interval at that level.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Set
open Formalgo Engine Engine.NativeReal BlockFlow.Impl

/-- Canonical mathematical node sums before and after the partial
root-to-leaf path. This is an invariant on the actual array. -/
def PrefixRep (B n : Nat) (w w' : Fin n → ℝ) (d : Nat) (t : Memory) : Prop :=
  ∀ e≤STLevels n, ∀ j<2^e,
    t.read (nodeAddr B e j)=if e<d then STNodeSum n w' e j else STNodeSum n w e j

-- Sketch: Initially all levels contain the original canonical sums.
theorem prefix_initial {B n : Nat} {tree : Nat → Nat → ℝ} {w w' : Fin n → ℝ}
    {t : Memory} (h : HeapRep B n tree t) (hi : STTreeInv n w tree) :
    PrefixRep B n w w' 0 t := by
  intro e he j hj
  simpa only [Nat.not_lt_zero,if_false] using (h e he j hj).trans (hi e he j hj)

-- Sketch: A bank-only fragment writes no represented tree cell.
theorem PrefixRep.frame {r B n d : Nat} {w w' : Fin n → ℝ} {t u : Memory}
    (h : PrefixRep B n w w' d t) (hf : PreservesOutside t u (registers r).contains)
    (hB : r+16≤B) : PrefixRep B n w w' d u := by
  intro e he j hj
  exact (hf _ (bank_outside r _ ((node_bound B n e j he hj).1.trans' hB))).trans (h e he j hj)

-- Sketch: At the unique enclosing interval, node_delta supplies
-- the new canonical value. All other intervals on that level
-- exclude the selected leaf, and every other level is unchanged.
theorem PrefixRep.advance {r B n d pos : Nat} {w : Fin n → ℝ} {i : Fin n}
    {x : ℝ} {t u : Memory}
    (h : PrefixRep B n w (Function.update w i x) d t) (hd : d≤STLevels n)
    (hp : pos<2^d) (hi : pos=i.val/2^(STLevels n-d)) (hB : r+16≤B)
    (hout : u.read (nodeAddr B d pos)=t.read (nodeAddr B d pos)+(x-w i))
    (hf : PreservesOutside t u (fun a => (registers r).contains a ∨ a=nodeAddr B d pos)) :
    PrefixRep B n w (Function.update w i x) (d+1) u := by
  intro e he j hj
  by_cases hed : e=d
  · subst e
    rw [if_pos (by omega)]
    by_cases hpos : j=pos
    · subst j
      rw [hout,h d hd pos hp,if_neg (by omega),hi,node_delta]
    · have hne : nodeAddr B d j≠nodeAddr B d pos := by
        intro hh
        exact hpos (node_inj hj hp hh).2
      rw [hf _ (by
        rintro (ha | ha)
        · exact bank_outside r _ (hB.trans (node_bound B n d j hd hj).1) ha
        · exact hne ha),h d hd j hj,if_neg (by omega)]
      exact (STNodeSum_update_of_not_contains n w i x (hi ▸ hpos)).symm
  · have hne : nodeAddr B e j≠nodeAddr B d pos := by
      intro hh
      exact hed (node_inj hj hp hh).1
    rw [hf _ (by
      rintro (ha | ha)
      · exact bank_outside r _ (hB.trans (node_bound B n e j he hj).1) ha
      · exact hne ha),h e he j hj]
    by_cases hlt : e<d
    · simp [hlt,show e<d+1 by omega]
    · simp [hlt,show ¬e<d+1 by omega]

-- Sketch: After the final leaf, every valid level lies in the
-- updated prefix and hence represents the canonical changed tree.
theorem PrefixRep.finished {B n : Nat} {w w' : Fin n → ℝ} {t : Memory}
    (h : PrefixRep B n w w' (STLevels n+1) t) :
    HeapRep B n (STNodeSum n w') t := by
  intro d hd j hj
  simpa only [if_pos (show d<STLevels n+1 by omega)] using h d hd j hj

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Set
