import Engine.NativeRealIndexedStorage

/-! # Register programs for native real arithmetic

Each instruction writes one register and can refer to previously
computed registers by index. Its four-cell encoding contains an
operation tag, absolute target address, and either operand addresses
or a literal. In particular this encoding performs no scalar arithmetic.
-/

namespace Engine.NativeReal.RegisterProgram

open Formalgo

inductive Step (N : Nat) where
  | literal (target : Fin N) (value : ℝ)
  | move (target source : Fin N)
  | binary (target : Fin N) (op : RealRAM.Operation) (left right : Fin N)

namespace Step

variable {N : Nat}

def target : Step N → Fin N
  | .literal d _ | .move d _ | .binary d _ _ _ => d

noncomputable def value (i : Step N) (v : Fin N → ℝ) : ℝ :=
  match i with
  | .literal _ a => a
  | .move _ a => v a
  | .binary _ op a b => evalOp op (v a) (v b)

noncomputable def run (i : Step N) (v : Fin N → ℝ) : Fin N → ℝ :=
  Function.update v i.target (i.value v)

def opTag : RealRAM.Operation → Nat
  | .add => 2
  | .sub => 3
  | .mul => 4
  | .div => 5
  | .less => 6

/-- A row has exactly four physical cells. Absolute references
are computed solely from the layout and the finite indices. -/
def row (s : Segment) (i : Step s.length) : Fin 4 → ℝ :=
  fun j => match j.val with
  | 0 => match i with
    | .literal _ _ => 0
    | .move _ _ => 1
    | .binary _ op _ _ => opTag op
  | 1 => s.addr i.target
  | 2 => match i with
    | .literal _ v => v
    | .move _ a | .binary _ _ a _ => s.addr a
  | _ => match i with
    | .binary _ _ _ b => s.addr b
    | _ => 0

end Step

abbrev Program (N : Nat) := List (Step N)

noncomputable def run {N : Nat} (p : Program N) (v : Fin N → ℝ) : Fin N → ℝ :=
  p.foldl (fun v i => i.run v) v

@[simp] theorem run_nil {N : Nat} (v : Fin N → ℝ) :
    run [] v = v := rfl

@[simp] theorem run_cons {N : Nat} (i : Step N) (p : Program N) (v : Fin N → ℝ) :
    run (i :: p) v = run p (i.run v) := rfl

theorem run_append {N : Nat} (p q : Program N) (v : Fin N → ℝ) :
    run (p ++ q) v = run q (run p v) := by
  simp [run, List.foldl_append]

def words (s : Segment) (p : Program s.length) : List ℝ :=
  p.flatMap (fun i => List.ofFn (i.row s))

theorem words_length (s : Segment) (p : Program s.length) :
    (words s p).length = 4 * p.length := by
  induction p with
  | nil => rfl
  | cons i p ih => simp [words] <;> omega

/-- The stream's physical record sequence begins at address p.
The remaining tape is left available for independent data. -/
def Packed (s : Segment) (p : Nat) : Program s.length → Memory → Prop
  | [], _ => True
  | i :: is, t => (∀ j : Fin 4, t.read (p+j.val) = i.row s j) ∧
      Packed s (p+4) is t

theorem Packed.frame {s : Segment} {p : Nat} {is : Program s.length}
    {t u : Memory} (h : Packed s p is t)
    (keep : ∀ a, p ≤ a → a < p + 4 * is.length → u.read a = t.read a) :
    Packed s p is u := by
  induction is generalizing p with
  | nil => trivial
  | cons i is ih =>
    refine ⟨fun j => (keep _ (by omega) (by simp; omega)).trans (h.1 j), ?_⟩
    apply ih h.2
    intro a ha hb
    apply keep a <;> simp_all <;> omega

end Engine.NativeReal.RegisterProgram
