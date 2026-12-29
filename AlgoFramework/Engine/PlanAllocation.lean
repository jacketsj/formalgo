import Engine.Allocate
import Engine.Algorithm
import Engine.Collect

/-! Deterministic allocation plans built from priced initialization and
indexed writes. A default row allocation charges once for storage;
arbitrary representative values are written one row at a time. -/

namespace Engine.Algorithm
variable {A V : Type}

/-- Default-valued row allocation uses the ordinary row allocation kernel. -/
def appendRowsDefault (V : Type) [Inhabited V] (len : A → Nat) :
    Algorithm (fun x => (x, List.replicate (len x) (default : V))) where
  kernel := Kernel.allocateRows V len
  cost x := len x + 1
  correct _ := ⟨_, _, ⟨rfl, rfl⟩, rfl, Nat.le_refl _⟩

/-- Natural-valued initialization is a single priced allocation even
when its initial value depends on the input. -/
def appendRowsNat (len init : A → Nat) :
    Algorithm (fun x => (x, List.replicate (len x) (init x))) where
  kernel := Kernel.allocate len init
  cost x := len x + 1
  correct := Kernel.solves_allocate len init (fun _ => rfl)

/-- Allocate default rows and then fill each position from the original
input, which remains available and unchanged throughout the writes. -/
def fillRows [Inhabited V] (len : A → Nat) (value : A → Nat → V) :
    Algorithm (fun x => (x, (List.range (len x)).map (value x))) where
  kernel := (Kernel.allocateRows V len).thenDo
    (Kernel.forRange (fun state => len state.1)
      (fun state i => (state.1, state.2.set i (value state.1 i))))
  cost x := (len x + 1) + (2 * len x + 3)
  correct := by
    intro x
    let initial := (x, List.replicate (len x) (default : V))
    have alloc : (Kernel.allocateRows V len).Meets x (fun y => y = initial) (len x + 1) :=
      (appendRowsDefault V len).correct x
    apply alloc.thenDo
    rintro _ rfl
    let I (i : Nat) (state : A × List V) :=
      state.1 = x ∧ state.2 = (List.range i).map (value x) ++ List.replicate (len x - i) default
    have hi : I 0 initial := by simp [I, initial]
    have fill := Kernel.meets_forRange (fun state : A × List V => len state.1)
      (fun state i => (state.1, state.2.set i (value state.1 i))) I hi (by
        intro i state hs hlen hlt
        obtain ⟨hfst, hsnd⟩ := hs
        refine ⟨congrArg len hfst, hfst, ?_⟩
        change state.2.set i (value state.1 i) =
          (List.range (i + 1)).map (value x) ++ List.replicate (len x - (i + 1)) default
        rw [hfst, hsnd]
        have hsub : len x - i = (len x - (i + 1)) + 1 := by
          change i < len x at hlt
          omega
        rw [hsub, List.replicate_succ, List.set_append_right _ _ (by simp)]
        simp [List.range_succ, List.append_assoc])
    refine fill.weaken ?_ (Nat.le_refl _)
    intro y hy
    apply Prod.ext hy.1
    simpa [initial] using hy.2

/-- Tabulate an expression with constant work per item. -/
def tabulateAction [Inhabited V] (len : A → Nat) (entry : A → Nat → V) :
    Algorithm (fun x => (List.range (len x)).map (entry x)) :=
  (fillRows len entry).map Prod.snd

/-- Append rows initialized to an arbitrary input-dependent value.
The exact work includes default allocation and the indexed fill. -/
def appendRows [Inhabited V] (len : A → Nat) (init : A → V) :
    Algorithm (fun x => (x, List.replicate (len x) (init x))) :=
  (fillRows len (fun x _ => init x)).congr (fun _ => by
    simp [List.map_const'])

def replicate [Inhabited V] (len : A → Nat) (init : A → V) :
    Algorithm (fun x => List.replicate (len x) (init x)) :=
  (appendRows len init).map Prod.snd

def replicateNat (len init : A → Nat) :
    Algorithm (fun x => List.replicate (len x) (init x)) :=
  (appendRowsNat len init).map Prod.snd

/-- Reverse by allocating a fresh row array and writing each entry from
the corresponding reversed index of the original list. -/
def reverse (V : Type) [Inhabited V] : Algorithm (@List.reverse V) :=
  ((fillRows (fun xs : List V => xs.length)
    (fun xs i => (xs[xs.length - 1 - i]?).getD default)).map Prod.snd).congr (by
      intro xs
      apply List.ext_getElem
      · simp
      · intro i hi hj
        have hlt : i < xs.length := by simpa using hj
        rw [List.getElem_map, List.getElem_range, ← List.getElem?_reverse hlt,
          List.getElem?_eq_getElem hj, Option.getD_some])

end Engine.Algorithm
