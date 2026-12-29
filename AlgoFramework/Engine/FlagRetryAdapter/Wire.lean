import MachineKit.KernelRegion
import MachineKit.MobileAssign
import MachineKit.Field

/-!
# Compiled field routing over abstract layouts

The compiler does not lower a permutation of fields whose layouts are
variables. A `Wire` records the scalar expressions and the array
blocks selected by such a map. It is closed under projections and
pairing, so every routing step of the retry is compiled generically.
-/

namespace Engine.FlagRetry.Glue
open MachineKit.Control Layout Handles Formalgo.Lib.IR

theorem eval_split {W : Nat} {env : Env} {es : List Expr} {xs ys : List Nat}
    (h : evalExprs W env es = some (xs ++ ys)) :
    evalExprs W env (es.take xs.length) = some xs ∧
      evalExprs W env (es.drop xs.length) = some ys := by
  induction xs generalizing es with
  | nil => exact ⟨rfl, h⟩
  | cons x xs ih =>
    cases es with
    | nil => simp [evalExprs] at h
    | cons e es =>
      simp only [evalExprs, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, List.cons_append] at h
      obtain ⟨n, he, ns, hn, heq⟩ := h
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      obtain ⟨h₁, h₂⟩ := ih hn
      exact ⟨by simp [evalExprs, he, h₁], h₂⟩

structure Wire {A B : Type} [Layout A] [Layout B] (f : A → B) where
  terms : Terms (ready A 0) f
  order : List Nat
  arrays_eq : ∀ x, arrays (f x) = order.map (fun i => ((arrays x)[i]?).getD #[])
  valid : ∀ i ∈ order, i < count (A := A)

namespace Wire
variable {A B C : Type} [Layout A] [Layout B] [Layout C]

def id (A : Type) [Layout A] : Wire (fun x : A => x) where
  terms := (Field.root A 0).terms
  order := List.range (count (A := A))
  arrays_eq x := by
    apply List.ext_getElem
    · simp
    · intro i h _
      have h' : i < (arrays x).length := h
      simp [List.getElem?_eq_getElem h']
  valid _ h := List.mem_range.mp h

def fst {f : A → B × C} (w : Wire f) : Wire (fun x => (f x).1) where
  terms := ⟨w.terms.exprs.take (width (A := B)), fun {W x st} h => by
    have := (eval_split (xs := fields (f x).1) (ys := fields (f x).2) (w.terms.sound h)).1
    rwa [length] at this⟩
  order := w.order.take (count (A := B))
  arrays_eq x := by
    have h : arrays (f x).1 ++ arrays (f x).2 =
        w.order.map (fun i => ((arrays x)[i]?).getD #[]) := w.arrays_eq x
    have := congrArg (List.take (count (A := B))) h
    rwa [List.take_left' (blocks _), ← List.map_take] at this
  valid i h := w.valid i (List.mem_of_mem_take h)

def snd {f : A → B × C} (w : Wire f) : Wire (fun x => (f x).2) where
  terms := ⟨w.terms.exprs.drop (width (A := B)), fun {W x st} h => by
    have := (eval_split (xs := fields (f x).1) (ys := fields (f x).2) (w.terms.sound h)).2
    rwa [length] at this⟩
  order := w.order.drop (count (A := B))
  arrays_eq x := by
    have h : arrays (f x).1 ++ arrays (f x).2 =
        w.order.map (fun i => ((arrays x)[i]?).getD #[]) := w.arrays_eq x
    have := congrArg (List.drop (count (A := B))) h
    rwa [List.drop_left' (blocks _), ← List.map_drop] at this
  valid i h := w.valid i (List.mem_of_mem_drop h)

def pair {f : A → B} {g : A → C} (a : Wire f) (b : Wire g) : Wire (fun x => (f x, g x)) where
  terms := a.terms.pair b.terms
  order := a.order ++ b.order
  arrays_eq x := by
    change arrays (f x) ++ arrays (g x) = _
    rw [a.arrays_eq, b.arrays_eq, List.map_append]
  valid i h := (List.mem_append.mp h).elim (a.valid i) (b.valid i)

def zero (A : Type) [Layout A] : Wire (fun _ : A => (0 : Nat)) where
  terms := (Scalar.lit (R := ready A 0) 0 (fun h => by have := h.room; omega)).terms
  order := []
  arrays_eq _ := rfl
  valid _ h := absurd h List.not_mem_nil

def region {f : A → B} (w : Wire f) (h : w.order.Nodup) : KernelRegion (Engine.Kernel.act f) :=
  .ofMobile (Mobile.assign w.terms w.order
    (Selection.of_map f w.order h w.valid w.arrays_eq))

end Wire

theorem take_range'_min (s n k : Nat) :
    (List.range' s n).take k = List.range' s (min k n) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

@[simp] theorem count_pair {A B : Type} [Layout A] [Layout B] :
    count (A := A × B) = count (A := A) + count (A := B) := rfl

@[simp] theorem count_nat : count (A := Nat) = 0 := rfl

@[simp] theorem count_list : count (A := List Nat) = 1 := rfl

/-- Distinct projections select disjoint block ranges. -/
macro "wire_nodup" : tactic => `(tactic|
  (simp only [Wire.pair, Wire.fst, Wire.snd, Wire.id, Wire.zero, count_pair, count_nat,
      count_list, List.range_eq_range', take_range'_min, List.drop_range', List.take_append,
      List.drop_append, List.length_range', List.append_nil, List.nil_append]
   simp [List.nodup_append, List.nodup_range', List.mem_range'_1]
   all_goals (repeat' (first | intro _ | apply And.intro))
   all_goals omega))

/-! ## Gluing regions -/

open Engine

variable {A B C D : Type} [Layout A] [Layout B] [Layout C] [Layout D]

/-- Every run of a positive kernel takes at least one unit of work. -/
def Positive (p : Kernel A B) : Prop := ∀ x y k, p.run x y k → 0 < k

def comp {f : A → B} {g : B → C} (a : KernelRegion (Kernel.act f))
    (b : KernelRegion (Kernel.act g)) : KernelRegion (Kernel.act (fun x => g (f x))) :=
  (a.thenDo b).expand (k := 2) ⟨fun x y k h => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨2, ⟨f x, 1, 1, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, le_rfl⟩⟩

def onFst {f : A → B} (a : KernelRegion (Kernel.act f)) (C : Type) [Layout C] :
    KernelRegion (Kernel.act (fun x : A × C => (f x.1, x.2))) :=
  (KernelRegion.ofMobile (a.code.first C)).expand (k := 1) ⟨fun x y k h => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨1, ⟨⟨rfl, rfl⟩, rfl⟩, le_rfl⟩⟩

def swap (A B : Type) [Layout A] [Layout B] :
    KernelRegion (Kernel.act (fun x : A × B => (x.2, x.1))) :=
  (Wire.pair (Wire.id (A × B)).snd (Wire.id (A × B)).fst).region (by wire_nodup)

def onSnd {f : A → B} (a : KernelRegion (Kernel.act f)) (C : Type) [Layout C] :
    KernelRegion (Kernel.act (fun x : C × A => (x.1, f x.2))) :=
  comp (swap C A) (comp (onFst a C) (swap B C))

/-- Retain a leading frame around an arbitrary positive region. -/
def second {p : Kernel A B} (a : KernelRegion p) (h : Positive p) (C : Type) [Layout C] :
    KernelRegion (p.second C) :=
  (((swap C A).thenDo (.ofMobile (a.code.first C))).thenDo (swap B C)).expand (k := 3)
    ⟨fun x y k r => by
      obtain ⟨run, frame⟩ := r
      have := h _ _ _ run
      refine ⟨1 + k + 1, ⟨(y.2, x.1), 1 + k, 1, ⟨(x.2, x.1), 1, k, ⟨rfl, rfl⟩, ⟨run, rfl⟩,
      rfl⟩,
        ⟨Prod.ext frame rfl, rfl⟩, rfl⟩, by omega⟩⟩

omit [Layout A] [Layout B] in
theorem positive_second {p : Kernel A B} (h : Positive p) (C : Type) :
    Positive (p.second C) := fun _ _ _ r => h _ _ _ r.1

end Engine.FlagRetry.Glue
