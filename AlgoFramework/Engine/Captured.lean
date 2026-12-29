import Engine.Algorithm

/-! A captured parameter can be threaded unchanged through a traversal,
giving a deterministic plan for an ordinary parameterized fold, scan or
map. -/

namespace Engine.Kernel
variable {A B P S : Type}

/-- Moving a fixed parameter into the accumulator preserves the fold
and returns that parameter unchanged. -/
theorem foldl_captured (update : P → S → A → S) (xs : List A) (p : P) (s : S) :
    xs.foldl (fun (state : P × S) a => (state.1, update state.1 state.2 a)) (p, s) =
      (p, xs.foldl (update p) s) := by
  induction xs generalizing s <;> simp [*]

/-- The same parameter-threading principle for a scan, including the
emitted list and final state. -/
theorem scanResult_captured (update : P → S → A → S × B)
    (xs : List A) (p : P) (s : S) :
    scanResult (fun (state : P × S) a =>
      ((state.1, (update state.1 state.2 a).1), (update state.1 state.2 a).2)) xs (p, s) =
      ((scanResult (update p) xs s).1, (p, (scanResult (update p) xs s).2)) := by
  induction xs generalizing s <;> simp [scanResult, *]

/-- A scan with an unchanged parameter emits the pointwise map. -/
theorem scanResult_mapWith (f : P → A → B) (xs : List A) (p : P) :
    scanResult (fun p a => (p, f p a)) xs p = (xs.map (f p), p) := by
  induction xs <;> simp [scanResult, *]

end Engine.Kernel

namespace Engine.Algorithm
variable {A B P S : Type}

/-- Fold with a parameter supplied by the input. Its value is preserved
throughout the fold, while the final projection returns the accumulator. -/
def foldWith (update : P → S → A → S) :
    Algorithm (fun x : List A × P × S => x.1.foldl (update x.2.1) x.2.2) :=
  let step := fun (state : P × S) a => (state.1, update state.1 state.2 a)
  let full : Algorithm (fun x : List A × P × S => (x.1, x.1.foldl step x.2)) :=
    { kernel := Kernel.fold step
      cost := fun x => x.1.length + 1
      correct := (Kernel.fold_correct step).refine (fun _ _ h => Prod.ext h.1 h.2) }
  (full.map (fun x => x.2.2)).congr
    (fun x => congrArg Prod.snd (Kernel.foldl_captured update x.1 x.2.1 x.2.2))

/-- Emit a list using a parameter supplied alongside the input elements. -/
def mapWith (f : P → A → B) :
    Algorithm (fun x : List A × P => x.1.map (f x.2)) :=
  ((scan (fun p a => (p, f p a))).map Prod.fst).congr
    (fun x => congrArg Prod.fst (Kernel.scanResult_mapWith f x.1 x.2))

/-- Scan with a fixed input parameter and a separately evolving state. -/
def scanWith (update : P → S → A → S × B) :
    Algorithm (fun x : List A × P × S => Kernel.scanResult (update x.2.1) x.1 x.2.2) :=
  let step := fun (state : P × S) a =>
    ((state.1, (update state.1 state.2 a).1), (update state.1 state.2 a).2)
  ((scan step).map (fun x => (x.1, x.2.2))).congr
    (fun x => congrArg (fun y : List B × P × S => (y.1, y.2.2))
      (Kernel.scanResult_captured update x.1 x.2.1 x.2.2))

end Engine.Algorithm
