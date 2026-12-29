import Engine.Library.StoredList

/-! Decompose a persistent sequence in a constant number of reads.
One elimination rule works for pure reads, allocations and recursive
decisions. No default element of the logical sequence is required. -/
namespace Engine.Stored

open BinaryStore
variable {α A B V D X Y Z : Type} [Inhabited α]
  {s : Stored α A X} {v : Stored α V Z} {t : Stored α B Y}

namespace Head

def split (h : Head v) (rows : Store α) (p : Nat) : Z × Nat :=
  let row := (rows[p - 1]?).getD default
  (h.get (row.1, row.2.1), row.2.2)

theorem split_ok (h : Head v) {rows : Store α} {p : Nat} {a : V} {xs : List V}
    (wf : WellFormed rows) (hr : (spine h).rep rows p (a :: xs)) :
    p ≠ 0 ∧ (v.prod (spine h)).rep rows (h.split rows p) (a, xs) := by
  change Rep rows p (.node (h.label a) (h.child a) (h.encode xs)) at hr
  cases p with
  | zero => cases hr.2
  | succ i =>
    obtain ⟨eq, left, right⟩ := hr.inspect wf
    refine ⟨Nat.succ_ne_zero _, ?_, right⟩
    change v.rep rows (h.get ((inspect rows (i + 1)).1, (inspect rows (i + 1)).2.1)) a
    rw [eq]
    exact h.load left

def choose (h : Head v) (where_ : Store α → X → Nat) (nil : Store α → X → D)
    (cons : Store α → X × Z × Nat → D) (rows : Store α) (x : X) :=
  let p := where_ rows x
  if p = 0 then nil rows x else cons rows (x, h.split rows p)

variable {h : Head v} {f : A → List V} {n : A → B} {g : A × V × List V → B}

theorem choose_ok (scrut : Read s (spine h) f) {nRun : Store α → X → D}
    {gRun : Store α → X × Z × Nat → D}
    (law : Store α → D → B → Prop) (source : A → List V → B)
    (hn : ∀ a, source a [] = n a)
    (hg : ∀ a b bs, source a (b :: bs) = g (a, b, bs))
    (empty : ∀ {rows x a}, WellFormed rows → s.rep rows x a → law rows (nRun rows x) (n a))
    (cons : ∀ {rows x a}, WellFormed rows → (s.prod (v.prod (spine h))).rep rows x a →
      law rows (gRun rows x) (g a))
    {rows : Store α} {x a} (wf : WellFormed rows) (hx : s.rep rows x a) :
    law rows (h.choose scrut.run nRun gRun rows x) (source a (f a)) := by
  have hr := scrut.ok wf hx
  unfold choose
  cases e : f a with
  | nil =>
    rw [e] at hr
    have hz : scrut.run rows x = 0 := Rep.nil_iff.mp hr
    simp only [hz, if_true, hn]
    exact empty wf hx
  | cons b bs =>
    rw [e] at hr
    obtain ⟨hp, next⟩ := h.split_ok wf hr
    simp only [if_neg hp, hg]
    exact cons wf ⟨hx, next⟩

end Head

variable {h : Head v} {f : A → List V} {n : A → B} {g : A × V × List V → B}

def Read.listCase (scrut : Read s (spine h) f) (nil : Read s t n)
    (cons : Read (s.prod (v.prod (spine h))) t g) (source : A → List V → B)
    (hn : ∀ a, source a [] = n a)
    (hg : ∀ a b bs, source a (b :: bs) = g (a, b, bs)) :
    Read s t (fun a => source a (f a)) where
  run := h.choose scrut.run nil.run cons.run
  ok := Head.choose_ok scrut t.rep source hn hg nil.ok cons.ok

def Write.listCase (scrut : Read s (spine h) f) (nil : Write s t n)
    (cons : Write (s.prod (v.prod (spine h))) t g) (source : A → List V → B)
    (hn : ∀ a, source a [] = n a)
    (hg : ∀ a b bs, source a (b :: bs) = g (a, b, bs)) :
    Write s t (fun a => source a (f a)) where
  run := h.choose scrut.run nil.run cons.run
  ok := Head.choose_ok scrut (fun rows (y : Store α × Y) b =>
    WellFormed y.1 ∧ (∃ r, y.1 = rows ++ r) ∧ t.rep y.1 y.2 b) source hn hg nil.ok cons.ok

def DecisionCode.listCase {C F W G : Type} {input : Stored α C W} {frame : Stored α F G}
    {n : A → Decision C F B} {g : A × V × List V → Decision C F B}
    (scrut : Read s (spine h) f) (nil : DecisionCode s input frame t n)
    (cons : DecisionCode (s.prod (v.prod (spine h))) input frame t g)
    (source : A → List V → Decision C F B) (hn : ∀ a, source a [] = n a)
    (hg : ∀ a b bs, source a (b :: bs) = g (a, b, bs)) :
    DecisionCode s input frame t (fun a => source a (f a)) where
  run := h.choose scrut.run nil.run cons.run
  ok := Head.choose_ok scrut (DecisionRep input frame t) source hn hg nil.ok cons.ok

end Engine.Stored
