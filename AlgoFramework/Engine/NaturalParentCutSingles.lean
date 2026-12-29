import Engine.NaturalParentCuts

/-! # Complete a local cut family by its auxiliary singleton rows

The packed parent has at most one exterior dummy. Append its
singleton when present and the three auxiliary terminal
singletons to the occupied local cut rows. Only the local CSR
arrays are copied, once each; the original inverse table is
retained unchanged. -/

namespace Engine.NaturalParentCuts

open Engine Engine.Library MachineKit.Control

def extras (x : Input) : List Nat :=
  (if active x < size x then [active x] else []) ++ [size x,size x+1,size x+2]

def extraCount (x : Input) : Nat := if active x < size x then 4 else 3

def extraLabel (x : Input) (i : Nat) : Nat :=
  if active x < size x then if i = 0 then active x else size x+i-1 else size x+i

-- Sketch: The only optional row occupies the first position;
-- the remaining three positions enumerate the auxiliary nodes.
theorem extra_eq (x : Input) : (List.range (extraCount x)).map (extraLabel x) = extras x := by
  by_cases h : active x < size x
  · simp [extraCount,extraLabel,extras,h,List.range_succ]
  · simp [extraCount,extraLabel,extras,h,List.range_succ]

def newEnd (z : Output) (i : Nat) : Nat :=
  if i < z.2.1.length then Coordinates.read z.2.1 i else z.2.2.length+(i-z.2.1.length)+1

def newCell (z : Output) (i : Nat) : Nat :=
  if i < z.2.2.length then Coordinates.read z.2.2 i else extraLabel z.1 (i-z.2.2.length)

def completed (z : Output) : Output :=
  (z.1,(List.range (z.2.1.length+extraCount z.1)).map (newEnd z),
    (List.range (z.2.2.length+extraCount z.1)).map (newCell z))

def singlesPlan : Algorithm completed :=
  ((Algorithm.fillRows (fun z : Output => z.2.1.length+extraCount z.1) newEnd).thenDo
    (Algorithm.fillRows (fun z : Output × List Nat => z.1.2.2.length+extraCount z.1.1)
      (fun z i => newCell z.1 i))).map (fun z => (z.1.1.1,z.1.2,z.2))

-- Sketch: Both filled arrays are allocated at their original
-- local length plus at most four auxiliary singleton rows.
theorem singles_cost (z : Output) : singlesPlan.cost z ≤ 3*z.2.1.length+3*z.2.2.length+33 := by
  change ((z.2.1.length+extraCount z.1)+1+(2*(z.2.1.length+extraCount z.1)+3))+
    ((z.2.2.length+extraCount z.1)+1+(2*(z.2.2.length+extraCount z.1)+3))+1 ≤ _
  unfold extraCount
  split <;> omega

-- Sketch: Append the additional cells to the source payload;
-- every original end is unchanged and each new row adds one.
theorem completed_eq (x : Input) (rs : List (List Nat)) :
    completed (x,Segments.encode rs) = (x,Segments.encode (rs++(extras x).map (fun a => [a]))) := by
  have hread (l : List Nat) (f : Nat → Nat) (n : Nat) :
      ((List.range (l.length+n)).map (fun i => if i < l.length then Coordinates.read l i
        else f (i-l.length))) = l++(List.range n).map f := by
    rw [List.range_add,List.map_append,List.map_map]
    congr 1
    · calc
        _ = (List.range l.length).map (Coordinates.read l) := by
          apply List.map_congr_left
          intro i hi
          exact if_pos (List.mem_range.mp hi)
        _ = _ := FlatRuns.read_range l
    · apply List.map_congr_left
      intro i hi
      simp
  have hextra : (extras x).length = extraCount x := by rw [← extra_eq]; simp
  have hends (base : Nat) (ls : List (List Nat)) (ys : List Nat) :
      Segments.endsFrom base (ls++ys.map (fun a => [a])) = Segments.endsFrom base ls ++
        ((List.range ys.length).map (fun i => base+ls.flatten.length+i+1)) := by
    induction ls generalizing base with
    | nil =>
      induction ys generalizing base with
      | nil => rfl
      | cons y ys ih =>
        simp only [List.nil_append,List.map_cons,Segments.endsFrom,List.length_cons,
          List.flatten_nil,List.length_nil,Nat.add_zero]
        have he := ih (base+1)
        simp only [List.nil_append,Segments.endsFrom,List.flatten_nil,List.length_nil,Nat.add_zero] at he
        rw [show base+(0+1) = base+1 by omega,he,List.range_succ_eq_map,List.map_cons,List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        simp only [Function.comp_apply,Nat.succ_eq_add_one]
        omega
    | cons l ls ih =>
      simp only [List.cons_append,Segments.endsFrom,List.cons_append,List.flatten_cons,List.length_append]
      rw [ih]
      simp only [Nat.add_assoc]
  have hflat (ys : List Nat) : (ys.map (fun a => [a])).flatten = ys := by
    induction ys <;> simp [*]
  unfold completed Segments.encode newEnd newCell
  dsimp only
  rw [hread (Segments.endsFrom 0 rs) (fun i => rs.flatten.length+i+1) _,
    hread,extra_eq,hends,hextra,List.flatten_append,hflat]
  simp

def output (x : Input) : Output := completed (grouped x)
def fullPlan : Algorithm output := plan.thenDo singlesPlan

end Engine.NaturalParentCuts
