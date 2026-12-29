import Engine.Library.FlatRuns.NatSums
import Engine.Library.FlatRuns.CSRCorrect

/-! Weighted scatter from encoded labeled keys. The primitive
source reads an immutable weight array by each key's remainder,
then adds that summand to its original row label. One traversal
constructs records and one scatter accumulates them. -/

namespace Engine.Library.FlatRuns.WeightedRows
open Engine Engine.Library.FlatRuns MachineKit.Control

/-- Common positive radix, row count, encoded labeled keys and
immutable weights indexed by each key's remaining coordinate. -/
abbrev Input := ℕ × ℕ × List ℕ × List ℕ

def records (x : Input) : List (ℕ × ℕ) :=
  x.2.2.1.map (fun z => (z/x.1,Coordinates.read x.2.2.2 (z%x.1)))

def output (x : Input) := NatSums.output (x.2.1,records x)

/-- One actual indexed packing pass followed by one weighted scatter. -/
def recordPlan : Algorithm (fun x : Input => (x.2.1,records x)) :=
  (Algorithm.fillRows (fun x : Input => x.2.2.1.length)
    (fun x i =>
      let z := Coordinates.read x.2.2.1 i
      (z/x.1,Coordinates.read x.2.2.2 (z%x.1)))).map
    (fun z => (z.1.2.1,z.2)) |>.congr (fun x => by
      congr 1
      change (List.range x.2.2.1.length).map ((fun z : ℕ =>
        (z/x.1,Coordinates.read x.2.2.2 (z%x.1))) ∘ Coordinates.read x.2.2.1)=_
      rw [←List.map_map,read_range]
      rfl)

def plan : Algorithm output := recordPlan.thenDo NatSums.plan

-- Sketch: Pack each encoded key once, then initialize the row
-- table and add each packed weighted record.
theorem plan_cost (x : Input) : plan.cost x=4*x.2.2.1.length+x.2.1+9 := by
  change (x.2.2.1.length+1+(2*x.2.2.1.length+3)+1)+
    NatSums.plan.cost (x.2.1,records x)=_
  rw [NatSums.plan_cost]
  simp only [records,List.length_map]
  omega

/-- At any row label, the weighted key stream of canonical
represented rows contains just that row's original summands. -/
-- Sketch: All keys of the current row decode to its label.
-- Induct over source rows; their labels strictly increase.
theorem encoded_sum (B s : ℕ) (rs : List (List ℕ)) (w : ℕ → ℕ) (hB : 0<B)
    (h : ∀ r∈rs,∀ j∈r,j < B) (k : ℕ) :
    ((CSR.encodeRows B s rs).map (fun z => if z/B=k then w (z%B) else 0)).sum =
      if s≤k then (((rs[k-s]?).getD []).map w).sum else 0 := by
  induction rs generalizing s with
  | nil => by_cases hs : s≤k <;> simp [CSR.encodeRows,hs]
  | cons r rs ih =>
    simp only [CSR.encodeRows,List.map_append,List.map_map,List.sum_append]
    have hh : r.map ((fun z : ℕ => if z/B=k then w (z%B) else 0) ∘ fun j => s*B+j)=
        r.map (fun j => if s=k then w j else 0) := by
      apply List.map_congr_left
      intro j hj
      have he := CSR.key_decode B s j hB (h r (by simp) j hj)
      simp only [Function.comp_apply,he.1,he.2]
    rw [hh,ih (s+1) (fun r hr j hj => h r (by simp [hr]) j hj)]
    by_cases hs : k<s
    · have hs' : ¬s≤k := by omega
      have ht : ¬s+1≤k := by omega
      have hne : s≠k := by omega
      simp [hs',ht,hne]
    · by_cases he : k=s
      · subst k
        simp
      · have hs' : s≤k := by omega
        have ht : s+1≤k := by omega
        have hne : s≠k := Ne.symm he
        have hu : k-s=(k-(s+1))+1 := by omega
        simp [hs',ht,hne,hu]

/-- The weighted scatter of a canonical labeled encoding
returns exactly the sum of each represented source row. -/
-- Sketch: Substitute the exact weighted scatter read theorem
-- and the labeled stream's local sum identity.
theorem read_encoded (B : ℕ) (rs : List (List ℕ)) (w : List ℕ)
    (hB : 0<B) (h : ∀ r∈rs,∀ j∈r,j < B) (k : Fin rs.length) :
    Coordinates.read (output (B,rs.length,CSR.encodeRows B 0 rs,w)) k.val =
      (rs[k.val].map (Coordinates.read w)).sum := by
  unfold output
  rw [NatSums.read_output (rs.length,records (B,rs.length,CSR.encodeRows B 0 rs,w)) k]
  unfold records
  rw [List.map_map]
  change ((CSR.encodeRows B 0 rs).map (fun z =>
    if z/B=k.val then Coordinates.read w (z%B) else 0)).sum=_
  rw [encoded_sum B 0 rs (Coordinates.read w) hB h k.val]
  simp [List.getElem?_eq_getElem k.isLt]

theorem solves : plan.kernel.Solves (fun x y => y=output x)
    (fun x => 4*x.2.2.1.length+x.2.1+9) := by
  apply plan.correct.bound
  intro x
  rw [plan_cost]

build_word compiled from solves

end Engine.Library.FlatRuns.WeightedRows
