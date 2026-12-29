import Engine.TreeGrowth
import Engine.TreeObservations

/-! Bounds inherited through both child relations. These laws do not
depend on the representation of a label or the shape of a tree. -/
namespace Engine.Tree

variable {A B : Type*} {L R : A → A → Prop} {a : A} {l r t : BinaryTree A}

/-- A common property of two independent observations on a tree. -/
theorem All.combine {P Q : A → Prop} (h : All P t) (g : All Q t)
    ⦃U : A → Prop⦄ (use : ∀ b, P b → Q b → U b) : All U t :=
  fun b hb => use b (h b hb) (g b hb)

/-- Any observation increasing on both sides is bounded below by
its value at the root, or any smaller value. Use an order dual for
an upper bound. -/
theorem Valid.lower [Preorder B] (h : Valid L R (.node a l r)) (f : A → B)
    {c : B} (root : c ≤ f a)
    (left : ∀ b, L a b → f a ≤ f b) (right : ∀ b, R a b → f a ≤ f b) :
    All (fun b => c ≤ f b) (.node a l r) :=
  h.all_of_root root (fun b hb => root.trans (left b hb))
    (fun b hb => root.trans (right b hb))

/-- A non-increasing observation has an upper bound everywhere. -/
theorem Valid.upper [Preorder B] (h : Valid L R (.node a l r)) (f : A → B)
    {c : B} (root : f a ≤ c)
    (left : ∀ b, L a b → f b ≤ f a) (right : ∀ b, R a b → f b ≤ f a) :
    All (fun b => f b ≤ c) (.node a l r) :=
  h.all_of_root root (fun b hb => (left b hb).trans root)
    (fun b hb => (right b hb).trans root)

end Engine.Tree
