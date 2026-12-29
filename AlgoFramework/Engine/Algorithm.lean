import Engine.Fold
import Engine.KernelMap

/-! A deterministic execution plan is indexed by its ordinary mathematical
function. Its kernel and work bound can be composed independently of the
pointwise theorem the caller ultimately proves about that function. -/

namespace Engine

structure Algorithm {A B : Type} (f : A → B) where
  kernel : Kernel A B
  cost : A → Nat
  correct : kernel.Solves (fun x y => y = f x) cost

namespace Algorithm
variable {A B C : Type} {f h : A → B} {g : B → C}

/-- One basic action; its implementation must be supplied by the compiler. -/
def act (f : A → B) : Algorithm f where
  kernel := Kernel.act f
  cost _ := 1
  correct := Kernel.solves_act f (fun _ => rfl)

def thenDo (a : Algorithm f) (b : Algorithm g) : Algorithm (fun x => g (f x)) where
  kernel := a.kernel.thenDo b.kernel
  cost x := a.cost x + b.cost (f x)
  correct x := (a.correct x).thenDo (by rintro _ rfl; exact b.correct (f x))

def map (a : Algorithm f) (g : B → C) : Algorithm (fun x => g (f x)) :=
  a.thenDo (act g)

def prepare (a : Algorithm f) (g : C → A) : Algorithm (fun x => f (g x)) :=
  (act g).thenDo a

def first (a : Algorithm f) (C : Type) : Algorithm (fun x : A × C => (f x.1, x.2)) where
  kernel := a.kernel.first C
  cost x := a.cost x.1
  correct := (a.correct.first C).refine (fun _ _ h => Prod.ext h.1 h.2)

def second (a : Algorithm f) (C : Type) : Algorithm (fun x : C × A => (x.1, f x.2)) where
  kernel := a.kernel.second C
  cost x := a.cost x.2
  correct := (a.correct.second C).refine (fun _ _ h => Prod.ext h.2 h.1)

def branch (test : A → Prop) [DecidablePred test] (a : Algorithm f) (b : Algorithm h) :
    Algorithm (fun x => if test x then f x else h x) where
  kernel := Kernel.branch test a.kernel b.kernel
  cost x := 1 + max (a.cost x) (b.cost x)
  correct := by
    intro x
    by_cases ht : test x
    · exact ((a.correct x).branch_true (q := b.kernel) ht).weaken
        (fun _ hy => by simpa [ht] using hy)
        (Nat.add_le_add_left (Nat.le_max_left _ _) 1)
    · exact ((b.correct x).branch_false (p := a.kernel) ht).weaken
        (fun _ hy => by simpa [ht] using hy)
        (Nat.add_le_add_left (Nat.le_max_right _ _) 1)

def bound (a : Algorithm f) (budget : A → Nat) (h : ∀ x, a.cost x ≤ budget x) :
    Algorithm f where
  kernel := a.kernel
  cost := budget
  correct := a.correct.bound h

def congr (a : Algorithm f) {g : A → B} (h : ∀ x, f x = g x) : Algorithm g where
  kernel := a.kernel
  cost := a.cost
  correct := a.correct.refine (fun x _ hy => hy.trans (h x))

/-- Transfer a pointwise mathematical correctness theorem to the
execution plan, keeping its full accumulated work bound. -/
theorem solves (a : Algorithm f) {goal : A → B → Prop}
    (h : ∀ x, goal x (f x)) : a.kernel.Solves goal a.cost :=
  a.correct.refine (fun x _ hy => hy.symm ▸ h x)

variable {S : Type}

/-- Fold from a supplied initial accumulator, projecting the result
after traversing the list. -/
def foldFrom (update : S → A → S) :
    Algorithm (fun x : List A × S => x.1.foldl update x.2) :=
  let full : Algorithm (fun x : List A × S => (x.1, x.1.foldl update x.2)) :=
    { kernel := Kernel.fold update
      cost := fun x => x.1.length + 1
      correct := (Kernel.fold_correct update).refine (fun _ _ h => Prod.ext h.1 h.2) }
  full.map Prod.snd

/-- Fold a list from a fixed initial accumulator. -/
def fold (update : S → A → S) (init : S) : Algorithm (fun xs : List A => xs.foldl update init) :=
  (foldFrom update).prepare (fun xs => (xs, init))

/-- Scan a list while updating and returning its accumulator. -/
def scan (update : S → A → S × B) :
    Algorithm (fun x : List A × S => Kernel.scanResult update x.1 x.2) where
  kernel := Kernel.scan update
  cost x := x.1.length + 1
  correct := (Kernel.scan_correct update).refine (fun _ _ h => h.1)

/-- A stateless map uses the scan traversal and projects its emitted list. -/
def listMap (f : A → B) : Algorithm (List.map f) :=
  (((scan (fun (_ : Nat) a => (0, f a))).prepare (fun xs => (xs, 0))).map Prod.fst).congr
    (by
      intro xs
      induction xs with
      | nil => rfl
      | cons a rest ih =>
        change f a :: (Kernel.scanResult (fun (_ : Nat) a => (0, f a)) rest 0).1 =
          f a :: rest.map f
        rw [ih])

end Algorithm
end Engine
