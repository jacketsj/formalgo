import MachineKit.VerifiedRegion

/-! Exact source-charge equations for typed region composition.
These equations expose only the actual algorithm prices, so
later path bounds need not reduce the large mobile code proof
or its polynomial construction certificate. -/
namespace MachineKit.Control.VerifiedRegion
open Engine Formalgo Formalgo.Lib.IR

variable {A B C : Type} [Layout A] [Layout B] [Layout C]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] {f h : A→B} {g : B→C}

-- Sketch: Sequential code pays the two source algorithm
-- charges at the original and actual intermediate input.
@[simp] theorem thenDo_cost [Loader A] [Layout.MetricBound B]
    (a : VerifiedRegion f) (b : VerifiedRegion g) (x : A) :
    (a.thenDo b).plan.cost x=a.plan.cost x+b.plan.cost (f x) := rfl

-- Sketch: Retaining the independent trailing frame does not
-- create another array traversal in the subcall's source price.
@[simp] theorem first_cost [Formalgo.Code C ℕ]
    (a : VerifiedRegion f) (x : A×C) : (a.first C).plan.cost x=a.plan.cost x.1 := rfl

-- Sketch: A source equation changes only the result proof.
@[simp] theorem congr_cost (a : VerifiedRegion f) (he : ∀ x,f x=h x) (x : A) :
    (a.congr he).plan.cost x=a.plan.cost x := rfl

-- Sketch: An explicitly chosen valid source allowance is the
-- actual stored price in the bounded algorithm.
@[simp] theorem ofBound_cost (a : Algorithm f) {l : ℕ} (c : Mobile a.kernel l) (w : A→ℕ)
    [Growth w] (hw : ∀ x,a.cost x≤w x) (x : A) : (ofBound a c w hw).plan.cost x=w x := rfl

@[simp] theorem ofPlan_cost (a : Algorithm f) {l : ℕ} (c : Mobile a.kernel l)
    [Growth a.cost] (x : A) : (ofPlan a c).plan.cost x=a.cost x := rfl

-- Sketch: A primitive fixed-size frame action pays one event.
@[simp] theorem action_cost (f : A→B) {l : ℕ} (c : Mobile (Algorithm.act f).kernel l) (x : A) :
    (action f c).plan.cost x=1 := rfl

-- Sketch: Only the actual chosen branch is charged, together
-- with its single independently compiled predicate test.
@[simp] theorem branch_cost (test : A→Prop) [DecidablePred test] (p : CheckedProbe test)
    (a : VerifiedRegion f) (b : VerifiedRegion h) (x : A) :
    (branch test p a b).plan.cost x=1+(if test x then a.plan.cost x else b.plan.cost x) := rfl

end MachineKit.Control.VerifiedRegion
