import Engine.BinaryLaw
import Engine.MethodPostprocess
import BlockFlow.Gen.BinaryReplay

/-! # Binary-law recursion from explicit fair-bit methods

Replace each conditional draw by a binary request tree. A
structural mass splitting inequality bounds all-path consumption
by depth times the mass, rather than a full binary tree.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape

open Engine BlockFlow.Gen.BinaryReplay

variable {S E A : Type} (law : BinaryLaw S E A) (drawM : S → Method Ret E)

def treeChild (f : S → Method Ret A) : S ⊕ A → Method Ret A :=
  Sum.elim f pure

def treeM : ℕ → S → Method Ret A
  | 0, x => pure (law.finish x)
  | d+1, x =>
    if law.stop x then pure (law.finish x)
    else do
      let e ← drawM x
      let l ← treeChild (treeM d) (law.left x e)
      let r ← treeChild (treeM d) (law.right x e)
      pure (law.merge x e l r)

theorem treeM_law (provide : ∀ q, PMF (Ret q))
    (hdraw : ∀ x, (drawM x).interpret provide = law.draw x) (d : ℕ) (x : S) :
    (treeM law drawM d x).interpret provide = law.run d x := by
  induction d generalizing x with
  | zero => rw [treeM,BinaryLaw.run_zero]; rfl
  | succ d ih =>
      rw [treeM,BinaryLaw.run_succ,BinaryLaw.step]
      split
      · rfl
      · rw [Method.interpret_bind,hdraw]
        have hc (s : S ⊕ A) :
            (treeChild (treeM law drawM d) s).interpret provide =
              BinaryLaw.child (law.run d) s := by
          cases s with
          | inl x => exact ih x
          | inr => rfl
        congr 1
        funext e
        rw [Method.interpret_bind,hc]
        congr 1
        funext l
        rw [Method.interpret_bind,hc]
        rfl

-- Sketch: Each recursive child is charged by its own mass.
-- Their combined mass is bounded on every possible draw reply.
theorem treeM_within (w : S → ℕ) (c : ℕ)
    (hdraw : ∀ x, law.stop x = false → (drawM x).Within (fun _ => 1) (c * w x))
    (hsplit : ∀ x e, law.stop x = false →
      BinaryLaw.weight w (law.left x e) + BinaryLaw.weight w (law.right x e) ≤ w x)
    (d : ℕ) (x : S) : (treeM law drawM d x).Within (fun _ => 1) (d * c * w x) := by
  induction d generalizing x with
  | zero => exact Method.within_pure _ _
  | succ d ih =>
      rw [treeM]
      cases hs : law.stop x with
      | true => exact Method.within_pure _ _
      | false =>
        simp only [hs, Bool.false_eq_true, if_false]
        have hc (s : S ⊕ A) : (treeChild (treeM law drawM d) s).Within (fun _ => 1)
            (d * c * BinaryLaw.weight w s) := by
          cases s with
          | inl x => exact ih x
          | inr => exact Method.within_pure _ _
        have hb (e : E) :
            (do let l ← treeChild (treeM law drawM d) (law.left x e)
                let r ← treeChild (treeM law drawM d) (law.right x e)
                pure (law.merge x e l r)).Within (fun _ => 1) (d * c * w x) := by
          apply ((hc _).bind fun l =>
            (hc _).bind (m := 0) fun r => Method.within_pure (law.merge x e l r) _).mono
          simp only [Nat.add_zero, ← Nat.mul_add]
          exact Nat.mul_le_mul_left _ (hsplit x e hs)
        apply ((hdraw x hs).bind hb).mono
        ring_nf
        omega

end BlockFlow.Ipm.Nonlinear.Tape
