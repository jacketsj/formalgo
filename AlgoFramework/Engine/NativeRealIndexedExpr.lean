import Engine.NativeRealIndexedStorage

/-! # Expressions over indexed real RAM data

Indirect reads are justified by an exact natural address. The
evaluation relation identifies a region of memory that must be
preserved while intermediate results are computed on a stack. -/
namespace Engine.NativeReal

open Formalgo

inductive IndexedExpr where
  | lit (c : ℝ)
  | reg (i : ℕ)
  | fetch (pointer : IndexedExpr)
  | app (op : RealRAM.Operation) (a b : IndexedExpr)

namespace IndexedExpr

def work : IndexedExpr → ℕ
  | .lit _ | .reg _ => 1
  | .fetch p => p.work + 1
  | .app _ a b => a.work + b.work + 1

def space : IndexedExpr → ℕ
  | .lit _ | .reg _ => 1
  | .fetch p => p.space
  | .app _ a b => max a.space (1 + b.space)

def emit (s : ℕ) : IndexedExpr → Code
  | .lit c => constant s c
  | .reg i => copy s i
  | .fetch p => (p.emit s).thenDo (load s s)
  | .app op a b => ((a.emit s).thenDo (b.emit (s+1))).thenDo (binary op s s (s+1))

/-- A load must point to an accessible cell. No conversion of
an arbitrary real to an integer occurs at run time. -/
inductive Computes (t : Memory) (R : ℕ → Prop) : IndexedExpr → ℝ → Prop where
  | lit (c : ℝ) : Computes t R (.lit c) c
  | reg {i : ℕ} {v : ℝ} (hi : R i) (h : t.read i = v) : Computes t R (.reg i) v
  | fetch {p : IndexedExpr} {i : ℕ} {v : ℝ}
      (hp : Computes t R p i) (hi : R i) (h : t.read i = v) : Computes t R (.fetch p) v
  | app (op : RealRAM.Operation) {a b : IndexedExpr} {x y : ℝ}
      (ha : Computes t R a x) (hb : Computes t R b y) :
      Computes t R (.app op a b) (evalOp op x y)

variable {t u : Memory} {R : ℕ → Prop} {a b : IndexedExpr} {x y : ℝ}

theorem Computes.frame (h : Computes t R a x) (keep : ∀ j, R j → u.read j = t.read j) :
    Computes u R a x := by
  induction h with
  | lit c => exact .lit c
  | reg hi h => exact .reg hi ((keep _ hi).trans h)
  | fetch _ hi h ih => exact .fetch ih hi ((keep _ hi).trans h)
  | app op _ _ i j => exact .app op i j

theorem Computes.add (ha : Computes t R a x) (hb : Computes t R b y) :
    Computes t R (.app .add a b) (x + y) := .app .add ha hb

theorem Computes.nadd {i j : ℕ} (ha : Computes t R a i) (hb : Computes t R b j) :
    Computes t R (.app .add a b) ((i+j:ℕ):ℝ) := by
  rw [Nat.cast_add]
  exact ha.add hb

theorem Computes.sub (ha : Computes t R a x) (hb : Computes t R b y) :
    Computes t R (.app .sub a b) (x - y) := .app .sub ha hb

theorem Computes.mul (ha : Computes t R a x) (hb : Computes t R b y) :
    Computes t R (.app .mul a b) (x * y) := .app .mul ha hb

theorem space_pos (e : IndexedExpr) : 0 < e.space := by
  induction e <;> simp only [space] <;> omega

end IndexedExpr
end Engine.NativeReal
