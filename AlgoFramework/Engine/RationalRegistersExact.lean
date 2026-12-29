import Engine.RationalRegistersWord

/-! Mathematical interpretation of a bounded arithmetic tape.
Every successful register update is canonical and exact. The
caller verifies operand indices and the chosen width cap at each
mathematical partialRegs; the compiled controller follows those prefixes
without receiving them as input. -/

namespace Engine.RationalWords.Registers

def operation (tag : Nat) (a b : ℚ) : ℚ :=
  if tag = 0 then a
  else if tag = 1 then a+b
  else if tag = 2 then a-b
  else if tag = 3 then a*b
  else if tag = 4 then a/b
  else if tag = 5 then |a|
  else 0

theorem service_exact (tag : Nat) (a b : ℚ) (ht : tag ≤ 5) :
    Service.reply (tag,encode a,encode b) = Service.scalar (encode (operation tag a b)) := by
  interval_cases tag <;> simp [Service.reply,operation,add_encode,sub_encode,mul_encode,div_encode,abs_encode]

def ratStep (p : Param) (xs : List ℚ) (i : Nat) : List ℚ :=
  let t := instruction p i
  xs.set t.2.1 (operation t.1 (Engine.Coordinates.read xs t.2.2.1)
    (Engine.Coordinates.read xs t.2.2.2))

def partialRegs (p : Param) (xs : List ℚ) (i : Nat) : List ℚ := (List.range i).foldl (ratStep p) xs

/-- A local source trace specifies actual register indices and bounded
input/output rational fields. It does not require any intermediate
unreduced cross product to fit the retained cap. -/
structure StepFits (p : Param) (xs : List ℚ) (i : Nat) : Prop where
  tag : (instruction p i).1 ≤ 5
  left : (instruction p i).2.2.1 < xs.length
  right : (instruction p i).2.2.2 < xs.length
  leftWithin : Guard.within p.1 (encode (Engine.Coordinates.read xs (instruction p i).2.2.1))
  rightWithin : Guard.within p.1 (encode (Engine.Coordinates.read xs (instruction p i).2.2.2))
  resultWithin : Guard.within p.1 (encode (operation (instruction p i).1
    (Engine.Coordinates.read xs (instruction p i).2.2.1)
    (Engine.Coordinates.read xs (instruction p i).2.2.2)))

private theorem read_map {xs : List ℚ} {i : Nat} (hi : i < xs.length) :
    Engine.Coordinates.read (xs.map encode) i = encode (Engine.Coordinates.read xs i) := by
  simp [Engine.Coordinates.read,hi]

theorem ratStep_exact (p : Param) (xs : List ℚ) (i : Nat) (h : StepFits p xs i) :
    step p (1,xs.map encode) i = (1,(ratStep p xs i).map encode) := by
  have hr : request p (1,xs.map encode) i =
      (p.1,(instruction p i).1,encode (Engine.Coordinates.read xs (instruction p i).2.2.1),
        encode (Engine.Coordinates.read xs (instruction p i).2.2.2)) := by
    unfold request
    dsimp only
    rw [read_map h.left,read_map h.right]
  have hs := service_exact (instruction p i).1
    (Engine.Coordinates.read xs (instruction p i).2.2.1)
    (Engine.Coordinates.read xs (instruction p i).2.2.2) h.tag
  have hy : Service.reply (request p (1,xs.map encode) i).2 =
      Service.scalar (encode (operation (instruction p i).1
        (Engine.Coordinates.read xs (instruction p i).2.2.1)
        (Engine.Coordinates.read xs (instruction p i).2.2.2))) := by rw [hr]; exact hs
  have ha : Guard.within p.1 (request p (1,xs.map encode) i).2.2.1 := by rw [hr]; exact h.leftWithin
  have hb : Guard.within p.1 (request p (1,xs.map encode) i).2.2.2 := by rw [hr]; exact h.rightWithin
  have hc : Guard.within p.1 (Service.reply (request p (1,xs.map encode) i).2).2.1 := by
    rw [hy]; exact h.resultWithin
  rw [step_exact p (1,xs.map encode) i ha hb hc,hy]
  simp [Service.scalar,ratStep,List.map_set]

/-- Every guarded update agrees with the exact rational tape, including
canonical re-encoding after each intermediate result. -/
theorem output_exact (p : Param) (xs : List ℚ)
    (h : ∀ i < p.2.1, StepFits p (partialRegs p xs i) i) :
    output (p,(1,xs.map encode)) = (p,(1,(partialRegs p xs p.2.1).map encode)) := by
  have aux (i : Nat) (hi : i ≤ p.2.1) :
      (List.range i).foldl (step p) (1,xs.map encode) = (1,(partialRegs p xs i).map encode) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [ih (by omega),ratStep_exact p (partialRegs p xs i) i (h i (by omega))]
      simp [partialRegs,List.range_succ,List.foldl_append]
  unfold output
  rw [aux _ le_rfl]

end Engine.RationalWords.Registers
