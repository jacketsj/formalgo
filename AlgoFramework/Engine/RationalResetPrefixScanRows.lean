import Engine.RationalResetPrefixScanExact

/-! Reset-separated rows return their ordinary inclusive prefix
arrays, including one leading zero for every empty or nonempty row.
Safety reduces to bounds on the individual row entries and prefixes. -/

namespace Engine.RationalWords.ResetPrefixScan

/-- Include the incoming accumulator and every subsequent prefix. -/
def rowPrefix (a : ℚ) : List ℚ → List ℚ
  | [] => [a]
  | b::bs => a :: rowPrefix (a+b) bs

def rowEvents (r : List ℚ) : List RatEvent := (0,0)::r.map (fun b => (1,b))

def events (rs : List (List ℚ)) : List RatEvent := rs.flatMap rowEvents

private def runFrom (a : ℚ) : List RatEvent → ℚ × List ℚ
  | [] => (a,[])
  | e::es =>
    let b := update a e
    let z := runFrom b es
    (z.1,b::z.2)

private theorem runFrom_append (a : ℚ) (l r : List RatEvent) :
    runFrom a (l++r) = (runFrom (runFrom a l).1 r |>.1,
      (runFrom a l).2++(runFrom (runFrom a l).1 r).2) := by
  induction l generalizing a with
  | nil => simp [runFrom]
  | cons e es ih => simp [runFrom,ih]

private theorem runFrom_ref (a : ℚ) (xs : List RatEvent) :
    (runFrom a xs).2 = (List.range xs.length).map (fun i => (xs.take (i+1)).foldl update a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons e es ih =>
    rw [runFrom,List.length_cons,List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map,List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil]
    rw [ih (update a e)]
    congr 1

private theorem runFrom_add_row (a : ℚ) (r : List ℚ) :
    a :: (runFrom a (r.map (fun b => (1,b)))).2 = rowPrefix a r := by
  induction r generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,runFrom,update,show (1:Nat)≠0 by decide,if_false,rowPrefix]
    rw [ih (a+b)]

private theorem runFrom_row (a : ℚ) (r : List ℚ) :
    (runFrom a (rowEvents r)).2=rowPrefix 0 r := by
  unfold rowEvents
  simp only [runFrom,update,if_true,add_zero]
  exact runFrom_add_row 0 r

private theorem runFrom_rows (a : ℚ) (rs : List (List ℚ)) :
    (runFrom a (events rs)).2=rs.flatMap (rowPrefix 0) := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    rw [events,List.flatMap_cons,runFrom_append]
    change (runFrom a (rowEvents r)).2++(runFrom (runFrom a (rowEvents r)).1 (events rs)).2 = _
    rw [runFrom_row,ih,List.flatMap_cons]

theorem prefixes_rows (rs : List (List ℚ)) :
    prefixes (events rs)=rs.flatMap (rowPrefix 0) := by
  rw [← runFrom_rows 0 rs,runFrom_ref]
  rfl

theorem safe_rows (C : Nat) (rs : List (List ℚ))
    (hcell : ∀ r∈rs,∀ a∈r,Guard.within C (encode a))
    (hpre : ∀ r∈rs,∀ a∈rowPrefix 0 r,Guard.within C (encode a)) :
    Safe C (events rs) := by
  constructor
  · intro e he
    obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp he
    rw [rowEvents,List.mem_cons] at he
    rcases he with rfl|he
    · exact Guard.zero_within _
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      exact hcell r hr a ha
  · intro i hi
    cases i with
    | zero => exact Guard.zero_within _
    | succ i =>
      have hlt : i<(events rs).length := hi
      have hm : prefixValue (events rs) (i+1) ∈ prefixes (events rs) :=
        List.mem_map.mpr ⟨i,List.mem_range.mpr hlt,rfl⟩
      rw [prefixes_rows] at hm
      obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp hm
      exact hpre r hr _ ha

theorem rowPrefix_length (a : ℚ) (r : List ℚ) :
    (rowPrefix a r).length=r.length+1 := by
  induction r generalizing a with
  | nil => rfl
  | cons b bs ih => simp [rowPrefix,ih]

end Engine.RationalWords.ResetPrefixScan
