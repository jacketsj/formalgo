import MachineKit.Layout
import MachineKit.Scalar
import MachineKit.Spans

/-! A projection carries both the location of its local fields and the
position of its array blocks. Neither address appears in the source. -/
namespace MachineKit.Control
open Formalgo.Lib.IR Layout

variable {A B C : Type} {R : Rep A}

/-- A contiguous view in a larger heap. -/
def Slice (offset : Nat) (part whole : FullHeap) : Prop :=
  ∃ left right, left.length = offset ∧ whole = left ++ part ++ right

theorem Slice.left {b : Nat} {xs ys zs : FullHeap} (h : Slice b (xs ++ ys) zs) :
    Slice b xs zs := by
  obtain ⟨l, r, hl, rfl⟩ := h
  exact ⟨l, ys ++ r, hl, by simp [List.append_assoc]⟩

theorem Slice.right {b : Nat} {xs ys zs : FullHeap} (h : Slice b (xs ++ ys) zs) :
    Slice (b + xs.length) ys zs := by
  obtain ⟨l, r, hl, rfl⟩ := h
  exact ⟨l ++ xs, r, by simp [hl], by simp [List.append_assoc]⟩

structure Field (R : Rep A) {B : Type} [Layout B] (f : A → B) where
  pos : Nat
  block : Nat
  words : ∀ {W x st}, R W x st → Span pos (fields (f x)) st.env
  fits : ∀ {W x st}, R W x st → ∀ v ∈ fields (f x), v < W
  buffers : ∀ {W x st}, R W x st → Slice block (arrays (f x)) st.heap

namespace Field

def root (A : Type) [Layout A] (limit : Nat) : Field (ready A limit) id where
  pos := 0
  block := 0
  words := by
    intro W x st h i hi
    rw [Nat.zero_add]
    exact h.values i hi
  fits h := h.fits
  buffers h := ⟨[], [], rfl, by simpa using h.heap⟩

variable [Layout B] [Layout C] {f : A → B × C}

def fst (r : Field R f) : Field R (fun x => (f x).1) where
  pos := r.pos
  block := r.block
  words h := (Span.append.mp (r.words h)).1
  fits h v hv := r.fits h v (List.mem_append_left _ hv)
  buffers h := (Slice.left (r.buffers h))

def snd (r : Field R f) : Field R (fun x => (f x).2) where
  pos := r.pos + width (A := B)
  block := r.block + count (A := B)
  words := by
    intro W x st h
    have hs : Span r.pos (fields (f x).1 ++ fields (f x).2) st.env := r.words h
    simpa only [length] using (Span.append.mp hs).2
  fits h v hv := r.fits h v (List.mem_append_right _ hv)
  buffers := by
    intro W x st h
    have hs : Slice r.block (arrays (f x).1 ++ arrays (f x).2) st.heap := r.buffers h
    simpa only [blocks] using hs.right

def scalar {v : A → Nat} (r : Field R v) : Scalar R v :=
  .var r.pos (fun h => Span.singleton.mp (r.words h))
    (fun h => r.fits h _ (List.mem_singleton_self _))

def size {v : A → List Nat} (r : Field R v) : Scalar R (fun x => (v x).length) :=
  .var r.pos (fun h => Span.singleton.mp (r.words h))
    (fun h => r.fits h _ (List.mem_singleton_self _))

end Field

/-- A tuple of simultaneous observations. Reading a whole record and
building one from its projections have the same contract. -/
structure Terms (R : Rep A) {B : Type} [Layout B] (f : A → B) where
  exprs : List Expr
  sound : ∀ {W x st}, R W x st → evalExprs W st.env exprs = some (fields (f x))

variable [Layout B] [Layout C]

def Field.terms {f : A → B} (r : Field R f) : Terms R f where
  exprs := refs r.pos (width (A := B))
  sound h := by simpa only [length] using refs_eval (r.words h) (r.fits h)

def Scalar.terms {f : A → Nat} (s : Scalar R f) : Terms R f where
  exprs := [s.expr]
  sound := by
    intro W x st h
    change _ = some [f x]
    simp [evalExprs, s.sound h]

theorem eval_append {W : Nat} {env : Env} {es ds : List Expr} {xs ys : List Nat}
    (h : evalExprs W env es = some xs) (j : evalExprs W env ds = some ys) :
    evalExprs W env (es ++ ds) = some (xs ++ ys) := by
  induction es generalizing xs with
  | nil =>
    simp only [evalExprs, Option.some.injEq] at h
    subst xs
    exact j
  | cons e es ih =>
    simp only [evalExprs, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨n, he, ns, hn, rfl⟩ := h
    simp [evalExprs, he, ih hn]

def Terms.pair {f : A → B} {g : A → C} (a : Terms R f) (b : Terms R g) :
    Terms R (fun x => (f x, g x)) where
  exprs := a.exprs ++ b.exprs
  sound h := eval_append (a.sound h) (b.sound h)

end MachineKit.Control
