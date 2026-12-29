import Engine.RationalRowBatchWord

/-! # Sparse simultaneous projection differences

Each matching edge reads the two old normalized coordinates.
The row reduction adds the head coordinate and subtracts the
tail coordinate, then multiplies by the edge amount divided by
two. The immutable old projection table is retained across all
records, and the destination table contains one delta per edge.
-/

namespace Engine.RationalWords.ReplayDelta

abbrev Edge := Nat × Nat × Words
abbrev View := List Words × Edge
abbrev Input := RowBatch.Input (List Words) Edge

def view (p : List Words) (e : Edge) : View := (p,e)
def restore (v : View) : List Words := v.1
def size (_ : View) : Nat := 2

def read (xs : List Words) (i : Nat) : Words := (xs[i]?).getD zero

def term (v : View) (i : Nat) : Nat × Words :=
  if i = 0 then (1,read v.1 v.2.2.1) else (2,read v.1 v.2.1)

/-- Doubling the denominator represents division by two. The
following guarded product canonically reduces this raw operand. -/
def halfRaw (x : Words) : Words := (x.1,2*x.2)

def post (e : Edge) (d : Words) : Service.Query := (3,d,halfRaw e.2.2)

def output := RowBatch.output size term view post
def work := RowBatch.work size view
def controller := RowBatch.controller size term view post

-- Sketch: Multiplying a normalized exact difference by the
-- unreduced half-amount still yields the canonical product.
theorem halfRaw_decode (x : Words) : decode (halfRaw x) = decode x / 2 := by
  rw [decode_eq,decode_eq]
  simp [halfRaw,Nat.cast_mul,div_div]
  ring

theorem mul_half_encode (a b : ℚ) :
    mul (encode a,halfRaw (encode b)) = encode (a*(b/2)) := by
  rw [mul,reduce_eq]
  congr 1
  apply Rat.cast_injective (α := ℝ)
  rw [model_decode,mulRaw,SignedRatio.model_mul]
  rw [← model_decode,← model_decode,halfRaw_decode,
    show decode (encode a) = a from domain.left a,
    show decode (encode b) = b from domain.left b]
  simp

-- Sketch: There are two guarded reduction steps and one
-- terminal product for each edge. The row controller includes
-- fixed allocation-free indexing and associated loop guards.
theorem work_eq (x : Input) :
    work x = x.1.2.2.1*(3*Guard.work (x.1.1,0,zero,zero)+16)+3 := by
  rw [work,RowBatch.work_eq]
  unfold RowBatch.volume size
  simp only [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul]
  simp only [Nat.cast_id]
  ring

theorem solves : controller.Solves (fun x y => y = output x) work :=
  RowBatch.solves size term view post

open MachineKit.Control

instance : Growth (fun x : Input => x.1.2.2.1*(3*Guard.work (x.1.1,0,zero,zero)+16)+3) := by
  unfold Guard.work Guard.cap
  dsimp only
  infer_instance

theorem solvesBound : controller.Solves (fun x y => y = output x)
    (fun x => x.1.2.2.1*(3*Guard.work (x.1.1,0,zero,zero)+16)+3) :=
  solves.bound (fun x => (work_eq x).le)

noncomputable def tree : InvariantProgram controller :=
  RowBatch.tree size term view restore post (fun _ _ => rfl)

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
-- The compiled row reduction retains both coordinate and edge tables.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solvesBound)

end Engine.RationalWords.ReplayDelta
